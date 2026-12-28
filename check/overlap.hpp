// C++17 bounded binary Turing-machine walks. No machine-specific rules.
// The caller specifies a known interval. All other cells are unknown.
// A local cycle repeats the full configuration in fixed coordinates.
// A budget result is inconclusive, including for cycles spanning many tiles.
#ifndef BB_OVERLAP_EXIT_HPP
#define BB_OVERLAP_EXIT_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace bb {

enum class Status : std::uint8_t { left, right, halted, budget, cycle };

struct Walk {
    Status status;
    std::uint64_t steps; // executed defined transitions, never the missing rule
    std::int64_t x;      // position after those transitions
    unsigned q;          // current state, A = 0
    std::int64_t lowest, highest; // inclusive read extent, lowest > highest if empty
    unsigned period;     // nonzero for a certified local cycle only
    bool read_any() const noexcept { return lowest <= highest; }
};

template <unsigned Radius = 8>
class Overlap {
    static_assert(2 <= Radius && Radius <= 11, "Radius must be 2..11");
    static constexpr int R = int(Radius), K = 2 * R - 1;
    using U = std::uint64_t;
    using I = std::int64_t;
    using B = std::uint32_t;
    struct Rule { int write, dx, next; };
    std::array<Rule,12> rules_{};
    unsigned states_;

    // tag: 0 not cached, 1 continue (including a tile exit), 2 halt, 3 cycle.
    // XOR changes exactly the cells whose symbols were altered. The read
    // extent comes from the actual walk, never from the tile boundaries.
    struct Tile {
        B data;
        std::uint8_t steps, period;
        std::int8_t low, high;
        B tag() const noexcept { return data >> 30; }
        int shift() const noexcept { return int((data >> 25) & 31u) - R; }
        unsigned next() const noexcept { return (data >> 22) & 7u; }
        B changes() const noexcept { return data & ((1u << K) - 1u); }
    };
    static_assert(sizeof(Tile) == 8);
    std::vector<Tile> center_, from_left_, from_right_;

    // Materialize the exact finite segment, capped at 255 transitions.
    // An open-addressed table holds complete local configurations. No hash
    // or truncated fingerprint decides equality. Exiting the tile ends the
    // segment immediately, so external cells play no part in this check.
    Tile calculate(B word, unsigned state, int l, int r, unsigned cap) const {
        B seen[512];
        std::uint8_t times[512];
        U occupied[8] = {};
        B v = word;
        unsigned q = state, t = 0, tag = 1, period = 0;
        int x = l, low = l, high = l;
        while (0 <= x && x <= l + r) {
            const B key = (v << 8) | (B(x) << 3) | q;
            unsigned h = (key * 2654435761u) >> 23;
            while ((occupied[h >> 6] >> (h & 63)) & 1u) {
                if (seen[h] == key) {
                    period = t - times[h];
                    tag = 3;
                    break;
                }
                h = (h + 1) & 511;
            }
            if (tag == 3 || t == cap) break;
            occupied[h >> 6] |= U(1) << (h & 63);
            seen[h] = key;
            times[h] = static_cast<std::uint8_t>(t);
            low = std::min(low, x);
            high = std::max(high, x);
            const Rule &a = rules_[(q << 1) | ((v >> x) & 1u)];
            if (!a.dx) { tag = 2; break; }
            v = (v & ~(1u << x)) | (B(a.write) << x);
            x += a.dx;
            q = unsigned(a.next);
            ++t;
        }
        B data = (B(tag) << 30) | (B(x - l + R) << 25) | (q << 22) | (v ^ word);
        return {data, std::uint8_t(t), std::uint8_t(period),
                std::int8_t(low-l), std::int8_t(high-l)};
    }

    static B load(const U *words, U at, unsigned width) noexcept {
        const unsigned k = unsigned(at & 63);
        const U *p = words + (at >> 6);
        U data = p[0] >> k;
        if (k + width > 64) data |= p[1] << (64 - k);
        return B(data) & ((1u << width) - 1u);
    }
    static void apply(U *words, U at, unsigned width, B mask) noexcept {
        const unsigned k = unsigned(at & 63);
        U *p = words + (at >> 6);
        p[0] ^= U(mask) << k;
        if (k + width > 64) p[1] ^= U(mask) >> (64 - k);
    }

public:
    // The usual "1RB0LA_...": two rules per row in read-0, read-1 order.
    // ---, HHH and an explicit Z target stop before the next write. A missing instruction
    // performs no transition. Other formats are rejected.
    explicit Overlap(std::string_view code) {
        if (code.size() < 6 || code.size() > 41 || code.size() % 7 != 6)
            throw std::invalid_argument("expected 1..6 rows of two binary instructions");
        states_ = unsigned((code.size() + 1) / 7);
        for (unsigned i = 0; i < states_; ++i) {
            if (i && code[7*i - 1] != '_')
                throw std::invalid_argument("expected an underscore between rows");
            for (unsigned s=0; s<2; ++s) {
                auto a = code.substr(7*i + 3*s, 3);
                if (a == "---" || a == "HHH") continue;
                if ((a[0]=='0' || a[0]=='1') && (a[1]=='L' || a[1]=='R') && a[2]=='Z') continue;
                if ((a[0]!='0' && a[0]!='1') || (a[1]!='L' && a[1]!='R') ||
                    a[2]<'A' || a[2]>='A'+int(states_))
                    throw std::invalid_argument("invalid instruction");
                rules_[2*i+s] = {a[0]-'0', a[1]=='R'?1:-1, a[2]-'A'};
            }
        }
        center_.resize(std::size_t(states_) << K);
        from_left_.resize(std::size_t(states_) << R);
        from_right_.resize(std::size_t(states_) << R);
    }
    unsigned states() const noexcept { return states_; }

    // Cell i occupies bit (i-origin)%64 of words[(i-origin)/64]. The array
    // has nWords initialized words. Padding outside [lo,hi) may hold arbitrary
    // bits, which cannot affect the walk and are preserved exactly.
    // The head moves first, then an interval exit is reported with no read
    // outside [lo,hi). The read at a missing instruction counts for the extent
    // only if the transition budget has not been exhausted.
    // Reuse an instance to reuse its cache. Each thread needs its own instance.
    Walk run(U *words, std::size_t nWords, I lo, I hi, I x, unsigned q,
             U maxSteps, I origin = 0) {
        if (lo == std::numeric_limits<I>::min() || hi < lo || lo < origin ||
            (hi != lo && (!words || ((U(hi) - U(origin) - 1) >> 6) >= nWords)))
            throw std::invalid_argument("known interval must fit storage and have a representable left exit");
        if (q >= states_) throw std::invalid_argument("invalid initial state");
        U t = 0;
        I low = hi, high = lo - 1;
        for (;;) {
            if (x < lo) return {Status::left,t,x,q,low,high,0};
            if (x >= hi) return {Status::right,t,x,q,low,high,0};
            if (t == maxSteps) return {Status::budget,t,x,q,low,high,0};

            const int l = int(std::min<U>(U(x) - U(lo), R-1));
            const int r = int(std::min<U>(U(hi) - U(x) - 1, R-1));
            const unsigned width = unsigned(l + r + 1);
            const U at = U(x) - U(origin) - U(l);
            const B v = load(words, at, width);
            Tile *slot = nullptr;
            if (l == R-1 && r == R-1) slot = &center_[(q << K) | v];
            else if (!r && l == R-1) slot = &from_right_[(q << R) | v];
            else if (!l && r == R-1) slot = &from_left_[(q << R) | v];
            Tile a;
            if (slot) {
                if (!slot->tag()) *slot = calculate(v,q,l,r,255);
                a = *slot;
            } else {
                a = calculate(v,q,l,r,255);
            }

            // Do not observe a halt beyond the requested number of steps.
            const U remaining = maxSteps - t;
            if (remaining < a.steps || (remaining == a.steps && a.tag()==2))
                a = calculate(v,q,l,r,unsigned(remaining));
            low = std::min(low, x + a.low);
            high = std::max(high, x + a.high);
            apply(words, at, width, a.changes());
            x += a.shift();
            q = a.next();
            t += a.steps;
            if (a.tag() == 2) return {Status::halted,t,x,q,low,high,0};
            if (a.tag() == 3) return {Status::cycle,t,x,q,low,high,a.period};
        }
    }
};
} // namespace bb
#endif
