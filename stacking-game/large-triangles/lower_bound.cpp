// lower_bound R D (g++ -O3 -std=c++17) : exact count-free DP. Rows 0..R-1 of an infinitely tall wedge |x|<=r, scanned row by row.
// Is there a family of disjoint footprints covering all these cells with total deficit <=D ? (pieces may hang below row R-1, disjointness kept everywhere)
// Footprints are regenerated here from the absorption rule, from scratch.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
#include <map>
#include <unordered_map>
#include <algorithm>
using namespace std; typedef pair<int,int> C; typedef unsigned __int128 M; typedef set<C> S;
// geometry: cell (r,c), 0<=c<=2r in the wedge; up iff c even. translations: (dr,dc) with dc even.
static vector<C> nb(C q){int r=q.first,c=q.second; vector<C> v={{r,c-1},{r,c+1}}; if(((c%2)+2)%2==0) v.push_back({r+1,c+1}); else v.push_back({r-1,c-1}); return v;}
struct St{S cells;C top;}; // a stack: footprint + target
static vector<set<S>> mem[2];
static S shiftS(const S&s,int dr,int dc){S t; for(auto q:s) t.insert({q.first+dr,q.second+dc}); return t;}
static const set<S>& stacks(int par,int s){ // stacks of s tokens on target (0,par), as an increasing absorption sequence (last absorbed = largest allowed)
  static map<pair<int,int>,set<S>> memo; auto k=make_pair(par,s); auto it=memo.find(k); if(it!=memo.end()) return it->second; set<S> res; C t(0,par);
  if(s==1) res.insert(S{t}); else for(int a=1;2*a<=s;a++) for(C u:nb(t)){int p2=((u.second%2)+2)%2; set<S> A=stacks(par,s-a),B=stacks(p2,a); for(auto&b:B){S bb=shiftS(b,u.first,u.second-p2); for(auto&x:A){bool ok=true; for(auto q:bb) if(x.count(q)){ok=false;break;} if(ok){S y=x; y.insert(bb.begin(),bb.end()); res.insert(y);} } } }
  return memo[k]=res; }
struct HH{size_t operator()(const M&m)const{uint64_t h=(uint64_t)m*0x9E3779B97F4A7C15ull^(uint64_t)(m>>64)*0xC2B2AE3D27D4EB4Full; h^=h>>32; return h*0xD6E8FEB86659FD93ull;}};
int main(int a,char**v){int R=atoi(v[1]),D=atoi(v[2]); set<vector<C>> cl[2]; int cnt=0;
  for(int s=1;s<=10;s++) for(int p=0;p<2;p++) for(auto&x:stacks(p,s)){ C m=*x.begin(); int q=((m.second%2)+2)%2; vector<C> z; for(auto c:x) z.push_back({c.first-m.first,c.second-m.second}); if(cl[q].insert(z).second) cnt++; }
  int RR=R+3; vector<C> cells; map<C,int> id; for(int r=0;r<RR;r++) for(int c=0;c<=2*r;c++){id[{r,c}]=cells.size(); cells.push_back({r,c});} int N=R*R;
  vector<unordered_map<M,int,HH>> L(N+1); L[0][0]=0; size_t tot=0,peak=0;
  for(int i=0;i<N;i++){ vector<pair<M,int>> pl; int par=cells[i].second&1; for(auto&z:cl[par]){ M m=0; bool ok=true; int up=0; for(auto c:z){auto it=id.find({cells[i].first+c.first,cells[i].second+c.second}); if(it==id.end()){ok=false;break;} int j=it->second-i; if(j<0||j>=127){printf("range %d\n",j);return 1;} m|=(M)1<<j; up+=(cells[it->second].second%2==0);} if(ok) pl.push_back({m,4-up}); }
    size_t sz=L[i].size(); tot+=sz; peak=max(peak,sz);
    for(auto&e:L[i]) for(auto&q:pl){ if(q.first&e.first) continue; int c=e.second+q.second; if(c>D) continue; M m=e.first|q.first; int j=i; while(m&1){m>>=1;j++;} if(j>=N){ printf("R=%d D=%d FEASIBLE classes=%d states=%zu\n",R,D,cnt,tot); return 0; } auto it=L[j].find(m); if(it==L[j].end()) L[j][m]=c; else if(c<it->second) it->second=c; }
    unordered_map<M,int,HH>().swap(L[i]); }
  printf("R=%d D=%d IMPOSSIBLE classes=%d states=%zu peak=%zu\n",R,D,cnt,tot,peak); }
