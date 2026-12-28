#pragma once
// Cross-check the 288-cell certificate with the overlap simulator.
// This program is not used by Rocq. Each row starts with arbitrary
// unobserved tapes, independently of all preceding rows.
#include "overlap.hpp"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using U = std::uint64_t;
const std::string tm = "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC";
static void require(bool b, const char* msg) {
    if (!b) throw std::runtime_error(msg);
}

// Bits are stored in physical order, least significant bit first.
constexpr I keep = 1 << 22;
static U data[2 * keep / 64 + 1];
static unsigned readbits(I p, int n) {
    require(p >= 0 && p+n <= 2*keep, "outside live interval");
    U bits = data[p/64] >> (p%64);
    if (p%64+n > 64) bits |= data[p/64+1] << (64-p%64);
    return unsigned(bits & ((1u << n) - 1));
}
static void put(I p, int n, unsigned val) {
    U change = readbits(p, n) ^ val;
    require(change < (1u << n), "oversized word");
    data[p/64] ^= change << (p%64);
    if (p%64+n > 64) data[p/64+1] ^= change >> (64-p%64);
}
static std::string edge(I p, I size) {
    std::string out;
    for (I j=1; j<=size; ++j) out += char('0'+readbits(p-j,1));
    return out;
}

// The only blank-tape simulation. The stream contract for 101110
// followed by blank tape is proved by ending_good in BB6StreamEngine.
static std::string boot() {
    I p=4096;
    unsigned q=0;
    for (int i=0; i<416; ++i) {
        const auto* t = tm.data()+7*q+3*readbits(p,1);
        require(t[0]!='-', "early halt");
        put(p,1,t[0]-'0');
        p += t[1]=='R' ? 1 : -1;
        q=t[2]-'A';
    }
    require(p==4098 && q==2 && readbits(p,6)==29, "wrong cut");
    for (I i=p+6; i<=4096+416; ++i) require(!readbits(i,1), "tail");
    return edge(p, 23+256*12);
}

struct Result { I dx, extra; U local; I margin; };
static Result replay(bb::Overlap<>& engine, const std::string& input,
                     const std::string& target, U trips) {
    const I start=I(input.size());
    I p=start, x=p, base=0, low=p, extra=0;
    unsigned q=2;
    for (I i=0; i<start; ++i) put(p-1-i, 1, input[i]-'0');
    // 0,1,2 encode 10110, 10111, 101110. The end of the vector is
    // the nearest word. Popping beyond it is forbidden.
    std::vector<unsigned char> st;
    st.reserve(keep);
    U local=0;
    auto pop = [&]() {
        for (;;) {
            require(!st.empty(), "requested a hidden right word");
            unsigned a=st.back(); st.pop_back();
            int len=a==2 ? 6 : 5;
            put(p,len,a==2 ? 29 : 13+16*a);
            p+=len; extra-=len;
            if (a==2) break;
        }
    };
    auto walk = [&](I lo) {
        auto r=engine.run(data,2*keep/64,std::max<I>(lo,0),p,x,q,1000000000);
        require(r.status==bb::Status::left || r.status==bb::Status::right,
                "halt, cycle or exhausted budget");
        require(r.x>=0, "requested an unknown left cell");
        q=r.q; x=r.x; local+=r.steps; low=std::min(low,base+r.lowest);
        return x==p;
    };
    int span=0, long_trips=0;
    for (U i=1; i<=trips; ++i) {
        require(q==2 && x==p, "bad C entry");
        const U before=local;
        // Apply the proved C entry. The remaining work is local.
        put(p,2,1); p+=2; --x; q=3;
        const int gap=std::max(64,span);
        I lo=p-gap;
        while (!walk(lo)) {
            if (!st.empty() && x+5<p && readbits(p-5,4)==13) pop();
            while (x+6<p && readbits(p-6,6)==29) {
                p-=6; st.push_back(2); extra+=6;
                while (x+5<p && readbits(p-5,4)==13) {
                    p-=5; st.push_back(readbits(p+4,1)); extra+=5;
                }
            }
            if (x+6<p) break;
            lo=x+1-gap;
        }
        for (;;) {
            if (x!=p) require(walk(0), "walked off left");
            if (q==2) break;
            pop();
        }
        require(p+base+extra==start+2*I(i), "stream length");
        if (p>keep+keep/2) {
            std::copy(data+keep/64,data+2*keep/64,data);
            base+=keep; p-=keep; x-=keep;
        }
        if (st.size()>3*keep/4) st.erase(st.begin(),st.begin()+keep/2);
        long_trips=local-before>20000 ? long_trips+1 : 0;
        require(long_trips<37,"gap budget");
        span=long_trips<3 ? 0 : std::min(524288,span*2+128);
    }
    require(q==2 && x==p && edge(p,target.size())==target, "wrong checkpoint");
    return {p+base-start,extra,local,low};
}
