// Compare the tile cache with a one-transition interpreter on every
// 15-bit window in every state, plus short and unaligned intervals.
#include "overlap.hpp"
#include <array>
#include <cstdlib>
#include <iostream>
using U = std::uint64_t;
using I = std::int64_t;
using B = std::array<U,3>;
static constexpr unsigned writes[]={1,1,1,0,1,0,0,0,0,1,0,1};
static constexpr int steps[]={1,-1,1,1,-1,1,-1,-1,1,-1,0,1};
static constexpr unsigned states[]={1,3,2,2,3,4,1,0,5,0,6,2};
static U tests=0;
static void test(bb::Overlap<>& runner, B a, I lo,I hi,I x,unsigned q,U cap) {
    auto b=a;
    auto r=runner.run(a.data(),a.size(),lo,hi,x,q,cap);
    U n=0; I mn=hi,mx=lo-1;
    bb::Status status;
    for(;;) {
        if(x<lo){status=bb::Status::left;break;}
        if(x>=hi){status=bb::Status::right;break;}
        if(n==cap){status=bb::Status::budget;break;}
        mn=std::min(mn,x);mx=std::max(mx,x);
        unsigned read=(b[x/64]>>(x%64))&1, k=2*q+read;
        if(!steps[k]){status=bb::Status::halted;break;}
        b[x/64]^=U(writes[k]^read)<<(x%64);
        q=states[k];x+=steps[k];++n;
    }
    if(a!=b||r.x!=x||r.q!=q||r.steps!=n||r.lowest!=mn||r.highest!=mx||r.status!=status){
        std::cerr<<"FAIL on case "<<tests<<" status "<<int(r.status)<<" vs "<<int(status)<<"\n";
        std::exit(1);
    }
    ++tests;
}
int main(){
    bb::Overlap<> runner("1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC");
    U seed=0x87523b91234;
    auto randomWord=[&](){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;};
    for(unsigned q=0;q<6;++q) for(U v=0;v<(1U<<15);++v) {
        B a{randomWord(),randomWord(),randomWord()};
        for(int i=0;i<15;++i){
            int x=57+i; U m=U(1)<<(x%64);
            a[x/64] = ((v>>i)&1) ? (a[x/64]|m) : (a[x/64]&~m);
        }
        test(runner,a,57,72,64,q,255);
        test(runner,a,57,72,57,q,255);
        test(runner,a,57,72,71,q,255);
    }
    for(unsigned i=0;i<20000;++i) {
        B a{randomWord(),randomWord(),randomWord()};
        I lo=I(randomWord()%65), hi=lo+1+I(randomWord()%120);
        I x=lo+I(randomWord()%U(hi-lo)); unsigned q=randomWord()%6;
        test(runner,a,lo,hi,x,q,randomWord()%512);
    }
    std::cout<<"PASS  "<<tests<<" differential comparisons against literal steps\n";
}
