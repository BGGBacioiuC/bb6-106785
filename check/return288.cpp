#include "stream288.hpp"
int main(int argc, char** argv) {
    try {
        require(argc==2,"pass the checkpoint file");
        std::ifstream in(argv[1]);
        bb::Overlap<> engine(tm);
        std::string w=boot(), next, saved;
        U prev=0, t=0;
        I total=0, saved_total=0;
        const auto t0=std::chrono::steady_clock::now();
        for (int k=1; k<=27; ++k) {
            require(bool(in>>t>>next) && t>prev && next.size()<=2048 &&
                    next.find_first_not_of("01")==std::string::npos,"checkpoint input");
            const auto r=replay(engine,w,next,t-prev);
            total+=r.dx;
            std::cout << k << " t=" << t << " dx=" << r.dx << " right=" << r.extra
                      << " local=" << r.local << " unused=" << r.margin
                      << " elapsed=" << std::chrono::duration<double>(
                          std::chrono::steady_clock::now()-t0).count() << std::endl;
            if (k==3) {
                require(t==43056149 && next.size()==288 && total+2==34936922,"prefix");
                saved=next; saved_total=total;
            }
            w=next; prev=t;
        }
        require(!(in>>next) && t==650123410 && w==saved &&
                total-saved_total==493171728,"missing cycle");
        std::cout << "PASS  288 cells, 607067261 trips, same C entry" << std::endl;
    } catch (const std::exception& e) {
        std::cerr << "FAIL  " << e.what() << std::endl; return 1;
    }
}
