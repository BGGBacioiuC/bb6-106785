// An isolated check of a return. Only 646 left cells are supplied.
// On the right the sole assumption is the excursion law for the hidden stream.
// Build with C++17 and the generic overlap.hpp. No blank-tape simulation,
// checkpoint access or counters from the finder are used here.
#include "overlap.hpp"
#include <iostream>
#include <fstream>
#include <chrono>
#include <string>
#include <algorithm>
#include <cstdint>
#include <vector>
#include <stdexcept>
using i64=std::int64_t;
using u64=std::uint64_t;
using Clock=std::chrono::steady_clock;
static void check(bool b,const char* why){if(!b)throw std::runtime_error(why);}
constexpr i64 margin=646;
constexpr u64 period=607067261;
static constexpr int keep=1<<22;
static u64 data[(2*keep)/64+1];
static int read(i64 p,int n){
 check(p>=0 && p+n<keep*2,"read outside known buffer");
 auto r=data[p/64]>>(p%64);
 if(p%64+n>64)r |= data[p/64+1]<<(64-p%64);
 return int(r & ((1u<<n)-1));
}
static void write(i64 p,int n,unsigned value){
 check(p>=0 && p+n<keep*2,"write outside buffer");
 const u64 mask=(1u<<n)-1;
 auto change=u64(read(p,n))^value;
 check(change<=mask,"bad word");
 data[p/64]^=change<<(p%64);
 if(p%64+n>64)data[p/64+1]^=change>>(64-p%64);
}
static std::string edge(i64 p){
 std::string s;for(i64 i=p-margin;i<p;++i)s.push_back(char('0'+read(i,1)));return s;
}
int main(int argc,char**argv){
 try {
  check(argc==2,"pass edge646.bits");
  std::string initial,extra;
  std::ifstream in(argv[1]);in>>initial;
  check(initial.size()==margin&&initial.find_first_not_of("01")==std::string::npos&&!(in>>extra),"bad edge");
  for(int i=0;i<margin;i++)write(i,1,initial[i]-'0');
  bb::Overlap<> engine("1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC");
  const auto start=Clock::now();
  std::vector<unsigned char> stack;
  stack.reserve(keep);
  i64 p=margin, x=margin, leftbase=0, tokenbase=0, shortest=margin;
  u64 local=0, length=0, delta=0;
  unsigned q=2;
  int long_trips=0, span=0;
  auto pop=[&](){
   check(!stack.empty(),"requested a token from the hidden stream");
   for(;;){
    check(!stack.empty(),"malformed group");
    unsigned a=stack.back();stack.pop_back();
    auto len=a==2?6:5;
    write(p,len,a==2?29:13+16*a);
    p+=len;length-=len;delta-=a?38:36;
    if(a==2)break;
   }
  };
  auto walk=[&](i64 lo){
   auto r=engine.run(data,2*keep/64,std::max<i64>(lo,0),p,x,q,1000000000);
   check(r.status==bb::Status::left||r.status==bb::Status::right,"undefined move or budget");
   check(r.x>=0,"unknown cell on left");
   q=r.q;x=r.x;local+=r.steps;shortest=std::min(shortest,leftbase+r.lowest);
   return x==p;
  };
  for(u64 i=1;i<=period;++i){
   check(q==2 && x==p,"bad entry point");
   u64 before=local;
   // Replace one C excursion by a D return and two bits 10.
   write(p,2,1);p+=2;--x;q=3;
   int gap=std::max(64,span);
   i64 lo=p-gap;
   while(!walk(lo)){
    if(x+5<p && read(p-5,4)==13)pop();
    while(x+6<p && read(p-6,6)==29){
     p-=6;stack.push_back(2);delta+=38;length+=6;
     while(x+5<p && read(p-5,4)==13){
      p-=5;unsigned a=read(p+4,1);stack.push_back(a);delta+=a?38:36;length+=5;
     }
    }
    if(x+6<p)break;
    lo=x+1-gap;
   }
   for(;;) {
    if(x!=p)check(walk(0),"walked off left");
    if(q==2)break;
    pop();
   }
   check(p+leftbase+length==margin+2*i,"stream length mismatch");
   if(p>keep+keep/2){
    std::copy(data+keep/64,data+keep*2/64,data);
    leftbase+=keep;p-=keep;x-=keep;
   }
   if(stack.size()>3*keep/4){
    stack.erase(stack.begin(),stack.begin()+keep/2);
    tokenbase+=keep/2;
   }
   if(local-before>20000)++long_trips;else long_trips=0;
   check(long_trips<37,"gap budget");
   span=long_trips<3?0:std::min(524288,span*2+128);
   if(i%10000000==0 || i==period)
    std::cerr<<"n="<<i<<" dx="<<leftbase+p-margin<<" tokens="<<tokenbase+stack.size()
     <<" bits="<<length<<" local="<<local<<" min="<<shortest<<" seconds="
     <<std::chrono::duration<double>(Clock::now()-start).count()<<std::endl;
  }
  std::cerr<<"CLOSE "<<edge(p)<<"\nextra crossing cost="<<delta<<std::endl;
  check(q==2&&x==p&&edge(p)==initial,"missing return");
  check(p+leftbase-margin==493171728&&tokenbase+stack.size()==133606631,"wrong gain");
  check(length==720962794&&local==1252047170381ULL,"wrong counters");
  std::cout<<"PASS  isolated 646 cells, no hidden token opened, same 646 cells and state C"<<std::endl;
  return 0;
 }catch(const std::exception&e){std::cerr<<"FAIL "<<e.what()<<std::endl;return 1;}
}
