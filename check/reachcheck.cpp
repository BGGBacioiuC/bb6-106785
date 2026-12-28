// Reach check from blank A. Dump intermediate finite witnesses.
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
constexpr u64 period=1073741824;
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
  const int offset=16384;
  unsigned state=0; int head=offset;
  const int bits[]={1,1,1,0,1,0,0,0,0,1,0,1};
  const int move[]={1,-1,1,1,-1,1,-1,-1,1,-1,0,1};
  const int next[]={1,3,2,2,3,4,1,0,5,0,6,2};
  for(unsigned j=0;j<10006816;++j){
   int k=2*state+read(head,1);
   check(k!=10 && head>=1 && head<2*offset,"bad boot");
   write(head,1,bits[k]); head+=move[k]; state=next[k];
  }
  check(head==offset+2504 && state==2,"wrong boot position");
  const std::string seed="10111101110101110101111011010110101111011110110101110101111011110110101111011110111101110101110101111011101011010111101110101111011101011101011110111010111010111";
  for(int j=head;j<=2*offset;++j)check(read(j,1)==(j<head+int(seed.size())?seed[j-head]-'0':0),"seed mismatch");
  std::cerr<<"BOOT 10006816 C 2504 "<<seed<<std::endl;
  bb::Overlap<> engine("1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC");
  const auto start=Clock::now();
  std::vector<unsigned char> stack;
  stack.reserve(keep);
  i64 p=head, x=head, leftbase=-offset, tokenbase=0, shortest=head, minstack=0;
  u64 local=0, length=0, delta=0;
  unsigned q=2;
  int long_trips=0, span=0;
  auto checkpoint=[&](u64 i){
   std::cout<<i<<" "<<leftbase+p<<" "<<tokenbase+stack.size()<<" "<<shortest<<" "<<minstack<<" "<<span<<" "<<long_trips<<" ";
   for(int a=1;a<=8192;++a)std::cout<<read(p-a,1);
   std::cout<<" ";
   if(!stack.size())std::cout<<"-";
   for(int a=1;a<=512 && a<=int(stack.size());++a)std::cout<<int(stack[stack.size()-a]);
   std::cout<<std::endl;
   shortest=leftbase+p;minstack=tokenbase+stack.size();
  };
  checkpoint(0);
  auto pop=[&](){
   check(!stack.empty(),"requested a token from the hidden stream");
   for(;;){
    check(!stack.empty(),"malformed group");
    unsigned a=stack.back();stack.pop_back();minstack=std::min(minstack,tokenbase+(i64)stack.size());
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
    if((!stack.empty()||tokenbase) && x+5<p && read(p-5,4)==13)pop();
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
   check(p+leftbase+length==2504+2*i,"stream length mismatch");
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
   if(i%4194304==0) checkpoint(i);
   if(i%10000000==0 || i==period)
    std::cerr<<"n="<<i<<" dx="<<leftbase+p<<" tokens="<<tokenbase+stack.size()
     <<" bits="<<length<<" local="<<local<<" min="<<shortest<<" seconds="
     <<std::chrono::duration<double>(Clock::now()-start).count()<<std::endl;
  }
  std::cerr<<"CLOSE "<<edge(p)<<"\nextra crossing cost="<<delta<<std::endl;
  check(q==2&&x==p&&edge(p)==initial,"missing return");
  check(p+leftbase==872209121&&tokenbase+stack.size()==236331249,"wrong gain");
  check(length==1275277031 && local==2214511312183ULL,"wrong counters");
  std::cerr<<"PASS  reached the proposed 646-cell edge from blank A"<<std::endl;
  return 0;
 }catch(const std::exception&e){std::cerr<<"FAIL "<<e.what()<<std::endl;return 1;}
}
