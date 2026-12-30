// Exploratory tests only. Input: plantri -a triangulations (no header).
// Build with c++ -O3 -std=c++20 or equivalent, with assertions enabled.
// Feed simple sphere triangulations of order up to 26 with cyclic neighbor lists.
// Tests are never read by Lean. Examples and details in PROJECTION.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#ifdef NDEBUG
#error Run with assertions enabled.
#endif
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include <cstdint>
using namespace std;
using u64=uint64_t;
struct DSU {
 vector<int> p;
 int add(){int x=p.size();p.push_back(x);return x;}
 int get(int a){
   while(a!=p[a]){p[a]=p[p[a]];a=p[a];}
   return a;
 }
 void bind(int a,int b){a=get(a);b=get(b);if(a!=b)p[max(a,b)]=min(a,b);}
};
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
 map<u64,int> blocks;
 DSU d;
 int reps=0;
 vector<char> extend;
 u64 rim=0;
 vector<int> ci;
 int x;int id(u64 mask){
   mask=min(mask,mask^(((u64(1)<<n)-1)^(u64(1)<<x)));
   auto i=blocks.try_emplace(mask,d.p.size());
   if(i.second){d.add();}return i.first->second;
 }
 void collect(){
   assert(reps<100000000);
   reps++;
   int a=id(classes[0]|classes[1]),b=id(classes[0]|classes[2]),c=id(classes[0]|classes[3]);
   d.bind(a,b);d.bind(a,c);
   ci.push_back(a);
   extend.push_back(any_of(begin(classes),end(classes),[&](u64 t){return !(t&rim);}));
 }
 void recurse(int i){
   if(i==n-1){collect();return;}
   u64 mask=prev[i],b=u64(1)<<ord[i];
   for(int k=0;k<4;++k)if(!(classes[k]&mask)){
     classes[k]^=b;recurse(i+1);classes[k]^=b;
   }
 }
 explicit Color(const Tri &t,int root):n(t.n),x(root){
   for(int i=0;i<n;i++)for(int j:t.adj[i])near[i]|=u64(1)<<j;
   rim=near[x];
   u64 used=u64(1)<<x;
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
int main(int argc,char**argv){
  int limit=argc>1?atoi(argv[1]):100000000;
  string s;
  int64_t tested=0,n=0,bad=0,multi=0,total=0,mx=0,reps=0,exact=0;
  while(n<limit&&getline(cin,s)){
    ++n;
    Tri t(s);
    for(int x=0;x<t.n;x++){
      if(t.adj[x].size()!=5)continue;
      // A triangle in the punctured graph fixes all global colour names.
      Color c(t,x);
      tested++;
      reps+=c.reps;
      vector<int> open(c.blocks.size()),num(c.blocks.size());
      for(int i=0;i<c.reps;++i){
        int a=c.d.get(c.ci[i]);
        num[a]++;
        open[a]+=c.extend[i];
      }
      int64_t q=0;
      for(size_t j=0;j<open.size();j++)if(num[j]){
        total++;
        q++;
        exact+=(4LL*open[j]==num[j]);
        if(4LL*open[j]<num[j]){
          if(++bad<=10)cerr<<s<<" hole "<<x<<" below quarter "<<open[j]<<"/"<<num[j]<<"\n";
        }
      }
      multi+=q>1;
      mx=max(mx,q);
    }
  }
  cout<<"graphs "<<n<<" holes "<<tested<<" classes "<<total<<" below "<<bad
      <<" mult "<<multi<<" max "<<mx<<" reps "<<reps<<" exact "<<exact<<endl;
  return bad?1:0;
}
