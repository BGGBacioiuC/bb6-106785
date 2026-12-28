// Short checks of the secondary C++ replay. The full run is separate.
#include "stream288.hpp"

template <class Run>
static void rejected(Run run, const std::string& reason) {
    try { run(); }
    catch (const std::runtime_error& e) {
        if (reason == e.what()) return;
        throw;
    }
    throw std::runtime_error("expected guard to reject");
}

int main(int argc, char** argv) {
    try {
        require(argc==2, "pass the checkpoint file");
        std::ifstream in(argv[1]);
        U n, m, start;
        std::string first, second, w;
        require(bool(in>>n>>first>>m>>second>>start>>w), "read words");
        require(n==8915 && first.size()==336 && start==43056149 && w.size()==288,
                "checkpoint sizes");
        const auto initial=boot();
        bb::Overlap<> engine(tm);
        const auto a=replay(engine,initial,first,n);
        require(a.dx==6052 && a.extra==11778 && a.local==17876465, "first link");
        first.at(0) = first[0]=='0' ? '1' : '0';
        rejected([&]{ replay(engine,initial,first,n); }, "wrong checkpoint");
        std::cout << "PASS  First 8915 trips matched. Flipping one target bit was rejected.\n";

        // For this guard test, no particular final prefix is required.
        const auto b=replay(engine,w,"",65536);
        require(b.margin>=0 && b.margin<60, "unexpected access depth");
        rejected([&]{ replay(engine,w.substr(0,228),"",65536); },
                 "requested an unknown left cell");
        std::cout << "PASS  65536 trips ran with 288 cells. With 228 cells the left guard fired.\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAIL  " << e.what() << std::endl;
        return 1;
    }
}
