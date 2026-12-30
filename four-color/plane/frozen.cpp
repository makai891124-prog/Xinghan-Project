// Exploratory tests only. Input: plantri -a triangulations (no header).
// Build with c++ -O3 -std=c++20 or equivalent, with assertions enabled.
// Feed simple sphere triangulations of order up to 26 with cyclic neighbor lists.
// Tests are never read by Lean. Examples and details in SPANNING.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
#include <iostream>
#include <unordered_map>
#include <sstream>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
using u64=uint64_t;
struct Tri {
 int n=0;
 vector<vector<int>> adj;
 Tri(string s){
   istringstream q(s);q>>n;string z;q>>z;
   assert(!q.fail());
   adj.resize(1);for(unsigned char c:z) if(c==',')adj.push_back({});else adj.back().push_back(c-'a');
   assert(n==(int)adj.size()&&n<=26&&n>=6);
   for(int v=0;v<n;v++)for(int u:adj[v])assert(u>=0&&u<n&&u!=v&&count(adj[u].begin(),adj[u].end(),v)==1);
 }
 pair<int,int> opp(int x,int y)const{
   auto &p=adj[x];int j=find(p.begin(),p.end(),y)-p.begin(),k=p.size();
   assert(j<k);return {p[(j+k-1)%k],p[(j+1)%k]};
 }

};
struct Color {
 int n;
 array<u64,28> near={}, prev={};
 array<int,28> ord{};
 u64 classes[4]={};
 struct Info{int num=0,eq=0;int even=0,odd=0;};
 unordered_map<u64,Info> keys;
 int x,reps=0;
 u64 flood(int v,u64 mask)const{
   u64 done=0, todo=(u64(1)<<v)&mask;
   while(todo){int i=countr_zero(todo);todo&=todo-1;done|=u64(1)<<i;todo|=near[i]&mask&~done;}
   return done;
 }
 int lab(int i)const{for(int j=0;j<4;j++)if(classes[j]>>i&1)return j;assert(false);return -1;}
 const Tri&t;
 void collect(){
  assert(reps<100000000);
  ++reps;
  for(int c=0;c<4;c++){
   u64 ymask=classes[c]&near[x];
   if(!has_single_bit(ymask))continue;
   int y=countr_zero(ymask);
   auto& m=keys[classes[c]];
   auto [a,b]=t.opp(x,y);
   int f=lab(a),g=lab(b);
   ++m.num;m.eq+=f==g;
   // Name the error colour black, b white, and use both assignments
   // of the remaining two colour names. Equal ends allow either second
   // shade on the path. Distinct ends uniquely specify the other shade.
   for(int d=0;d<4;d++)if(d!=c&&d!=f&&(f==g||g==d)){
      if(flood(a,classes[f]|classes[d])>>b&1){if(f==g)++m.even;else ++m.odd;}
   }
  }
 }
 void recurse(int i){
   if(i==n-1){collect();return;}
   u64 mask=prev[i],b=u64(1)<<ord[i];
   for(int k=0;k<4;++k)if(!(classes[k]&mask)){
     classes[k]^=b;recurse(i+1);classes[k]^=b;
   }
 }
 explicit Color(const Tri &t,int root):n(t.n),x(root),t(t){
   for(int i=0;i<n;i++)for(int j:t.adj[i])near[i]|=u64(1)<<j;
   u64 used=u64(1)<<x;
   // An intact triangle fixes global names, each partition counted once.
   ord[0]=t.adj[x][0];ord[1]=t.adj[x][1]; auto [a,b]=t.opp(ord[0],ord[1]);
   ord[2]=a==x?b:a;
   for(int k=0;k<3;++k){classes[k]=u64(1)<<ord[k];used|=classes[k];}
   assert(near[ord[1]]&classes[2]);
   assert(ord[2]!=x&&(near[ord[0]]&classes[2]));
   for(int i=3;i<n-1;++i){
     int best=-1;
     for(int j=0;j<n;j++)if(!(used>>j&1)){
       int score=64*popcount(near[j]&used)+popcount(near[j]);
       if(score>best){best=score;ord[i]=j;}
     }
     int v=ord[i];prev[i]=near[v]&used;used|=u64(1)<<v;
   }
   recurse(3);
   if(!reps){cerr<<"No coloring\n";exit(3);}
 }

};
int main(){
 string s;
 int64_t graphs=0,edges=0,rows=0,pins=0,unlinked=0,balanced=0,divisible=0;
 int64_t none=0,notied=0,nosignal=0,noimbalance=0,nomin=0,rare=0,zero=0,allnull=0;
 while(getline(cin,s)){
   Tri t(s);++graphs;
   int good=0,candidates=0,coarse=0;
   for(int x=0;x<t.n;x++){
     if(t.adj[x].size()!=5)continue;
     Color c(t,x);
     for(int y:t.adj[x])if(y>x||t.adj[y].size()!=5){
       ++edges;++candidates;
       int lo=t.n+1;
       int64_t sum=0;
       // The mask excludes x. Its intersection with the five neighbours is exactly {y}.
       for(const auto& [z,v]:c.keys)if(z>>y&1)lo=min(lo,popcount(z));
       bool hasRoute=false,hasDefect=false,hasSignal=false,minRoute=false;
       for(const auto& [z,v]:c.keys)if(z>>y&1){
         rows+=v.num;sum+=v.num;++pins;
         assert(v.even-v.odd==3*v.eq-v.num);
         bool path=v.even+v.odd!=0;
         bool diff=v.num!=3*v.eq;
         bool signal=v.num%3!=0;
         assert(path||!diff);
         assert(!signal||diff);
         hasRoute|=path;hasDefect|=diff;hasSignal|=signal;
         unlinked+=!path;balanced+=!diff;divisible+=!signal;
         if(popcount(z)==lo)minRoute|=path;
       }
       assert(sum>0);
       if(sum%3)++coarse;else ++zero;
       nomin+=!minRoute;
       notied+=!hasRoute;
       noimbalance+=!hasDefect;
       nosignal+=!hasSignal;
       good+=hasSignal;
     }
   }
   if(!candidates)++none;
   else{
     if(!good){
       if(++rare<=4)cerr<<"No witness on those edges "<<s<<"\n";
     }
     if(!coarse){
       if(++allnull<=3)cerr<<"All edge totals divisible "<<s<<"\n";
     }
   }
 }
 cout<<"graphs "<<graphs<<" edges "<<edges<<" rows "<<rows<<" pins "<<pins
     <<" unlinked "<<unlinked<<" balanced "<<balanced<<" divisible "<<divisible
     <<" no_min_route "<<nomin<<" no_route "<<notied<<" no_imbalance "<<noimbalance
     <<" no_signal "<<nosignal<<" divisible_edges "<<zero<<" no_candidate "<<none
     <<" all_totals_zero "<<allnull<<" missed "<<rare<<endl;
}
