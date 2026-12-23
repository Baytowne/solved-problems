// compares the two certified programs game by game: same full tables, same candidate values, same first and last cell for every game
#include "model.h"
#include <fstream>
struct GE{Key k;int64_t mn,mx,fm,lm,fx,ln;};
struct LR{Key k;int lo,hi;};
static vector<double> alg(string f,vector<string>&poly){ifstream i(f);vector<double> v;string l;while(getline(i,l)){size_t p=l.find(' ');v.push_back(stod(l.substr(0,p)));poly.push_back(l.substr(p));}return v;}
int main(int ac,char**av){static_assert(sizeof(LR)==sizeof(Key)+8);string a=av[1],b=av[2];vector<string> pa,pb;auto A=alg(a+".alg",pa),B=alg(b+".alg",pb);
  vector<int> o(A.size());iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[&](int x,int y){return A[x]<A[y];});bool same=A.size()==B.size();for(size_t i=0;same&&i<o.size();i++)if(A[o[i]]!=B[i]||pa[o[i]]!=pb[i])same=false;
  printf("candidate values %zu and %zu, same list (value and minimal polynomial): %s\n",A.size(),B.size(),same?"yes":"NO");
  map<int64_t,int> ix;for(size_t i=0;i<B.size();i++)ix[cell(B[i],0)]=i;auto conv=[&](int64_t c){auto it=ix.find(c&~3LL);if(it==ix.end())die("cell");int s=c&3;return 2*it->second+s;};
  unordered_map<Key,uint32_t,KyH> M;vector<array<int,2>> V;GE e;FILE*f=fopen(a.c_str(),"rb");while(fread(&e,sizeof e,1,f)==1){int64_t LO=e.ln<e.mn?e.ln:-1,HI=e.fx>e.mx?e.fx:-1;int lo=LO<0?0:conv(LO)+1,hi=HI<0?2*(int)B.size():conv(HI)-1;if(!M.emplace(e.k,V.size()).second)die("double table");V.push_back({lo,hi});}fclose(f);
  size_t rec=0,miss=0,diff=0;vector<char> seen(V.size(),0);LR r;f=fopen(b.c_str(),"rb");while(fread(&r,sizeof r,1,f)==1){rec++;auto it=M.find(r.k);if(it==M.end()){miss++;continue;}seen[it->second]++;if(V[it->second][0]!=r.lo||V[it->second][1]!=r.hi)diff++;}fclose(f);
  size_t un=0;for(char c:seen)un+=c!=1;printf("games %zu and %zu, tables not shared %zu + %zu, different life spans %zu  %s\n",V.size(),rec,miss,un,diff,same&&!miss&&!un&&!diff?"IDENTICAL":"DIFFERENT");}
