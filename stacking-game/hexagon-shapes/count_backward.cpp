// P2 "unstack": count constructible footprints of size n on the hexagonal grid by running the game BACKWARDS.
// State: map cell -> demand (number of tokens that must still be spread from it, itself included); total = n.
// Start {0:n}. Expand a cell of maximal demand d: it hands stacks b1>=b2>=... (sum d-1) to distinct EMPTY neighbours,
// each b <= half of what the cell holds at that instant (reverse golden rule). Finished when all demands are 1.
// usage: unstack n [radius]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include <chrono>
#include <map>
#include <sys/resource.h>
using namespace std;
typedef unsigned __int128 u128; typedef uint64_t u64;
#ifdef BIG
typedef u128 M; const int RAD=5; const int PL=6;
#else
typedef u64 M; const int RAD=4; const int PL=5;
#endif
static int NC; static int Q[128],R[128]; static M nb[128]; static int id[16][16];
static int perm[12][128]; const int NB=sizeof(M); static M T[12][NB][256];
static inline int pc(u64 x){return __builtin_popcountll(x);} static inline int pc(u128 x){return pc((u64)x)+pc((u64)(x>>64));}
static inline int lo(u64 x){return __builtin_ctzll(x);} static inline int lo(u128 x){return (u64)x?lo((u64)x):64+lo((u64)(x>>64));}
static const int DQ[6]={1,-1,0,0,1,-1},DR[6]={0,0,1,-1,-1,1};
static inline void iso(int k,int q,int r,int&a,int&b){ if(k>=6){swap(q,r);k-=6;} while(k--){int t=q;q=-r;r=t+r;} a=q;b=r; }
static inline int dist(int q,int r){return max(abs(q),max(abs(r),abs(q+r)));}
static inline M app(int k,M m){M o=0;for(int i=0;i<NB;i++)o|=T[k][i][(unsigned)(m>>(8*i))&255];return o;}
typedef array<M,PL> S; // bit planes of the demand
static int N; static u64 expanded=0,made=0,finals=0; static int need[64];
struct Bucket{vector<S>v;size_t lim=1<<16;void add(const S&s){v.push_back(s);if(v.size()>=lim){compact();lim=max<size_t>(1<<16,v.size()*3/2);v.reserve(lim);}}
 void compact(){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}};
static map<pair<int,int>,Bucket,greater<pair<int,int>>> B;
static vector<M> F; static size_t flim=1<<20;
static u64 PART=1,PI=0; 
static inline u64 mix(M m){u64 h=(u64)m^(u64)((u128)m>>64)*0x9E3779B97F4A7C15ull;h^=h>>32;h*=0xd6e8feb86659fd93ull;h^=h>>32;h*=0xd6e8feb86659fd93ull;h^=h>>32;return h;}
static M cache[1<<16];
static void fin(M m){ finals++; M b=m; for(int k=1;k<12;k++){M x=app(k,m);if(x<b)b=x;}
 u64 h=mix(b); if(PART>1&&(h>>20)%PART!=PI)return; if(cache[h&65535]==b)return; cache[h&65535]=b;
 F.push_back(b); if(F.size()>=flim){sort(F.begin(),F.end());F.erase(unique(F.begin(),F.end()),F.end());flim=max<size_t>(1<<20,F.size()*3/2);F.reserve(flim);} }
static bool feasible(const S&s,M occ){ // each pending cell needs ceil(log2 d) free neighbours, all disjoint
 M pend=0;for(int i=1;i<PL;i++)pend|=s[i]; int tot=0;M un=0;
 for(M p=pend;p;p&=p-1){int c=lo(p),d=0;for(int i=0;i<PL;i++)d|=((int)(s[i]>>c)&1)<<i; M f=nb[c]&~occ; if(pc(f)<need[d])return false; tot+=need[d];un|=f;}
 return pc(un)>=tot;}
static int DFSMAX=3;
static void emit(const S&s,M occ);
static void expandCell(S&s,M occ,int c,int left,int last){ // cell c holds `left` tokens; may hand out b<=min(last,left/2)
 if(left==1){emit(s,occ);return;}
 M f=nb[c]&~occ; if(pc(f)<need[left])return;
 for(int b=min(last,left/2);b>=1;b--){ // remaining left-b must be spread using pieces <=b on at most |f|-1 neighbours
  if((long)(left-b-1)>(long)b*(pc(f)-1))break;
  for(M g=f;g;g&=g-1){int x=lo(g);M X=(M)1<<x; for(int i=0;i<PL;i++)if(b>>i&1)s[i]|=X;
   expandCell(s,occ|X,c,left-b,b); for(int i=0;i<PL;i++)s[i]&=~X;} } }
static void step(S s){ // expand a cell of maximal demand
 expanded++; M occ=0;for(auto m:s)occ|=m; M top=occ;int d=0;for(int i=PL-1;i>=0;i--){M t=top&s[i];if(t){top=t;d|=1<<i;}}
 int c=lo(top);M X=(M)1<<c;for(int i=0;i<PL;i++)s[i]&=~X; s[0]|=X; expandCell(s,occ,c,d,d); }
static void emit(const S&s,M occ){
 made++; if(!feasible(s,occ))return; M top=occ;int d=0;for(int i=PL-1;i>=0;i--){M t=top&s[i];if(t){top=t;d|=1<<i;}}
 if(d==1){fin(occ);return;} if(d<=DFSMAX){step(s);return;}
 S b=s; for(int k=1;k<12;k++){S x;for(int i=0;i<PL;i++)x[i]=app(k,s[i]); if(x<b)b=x;} B[{d,pc(top)}].add(b); }
static u128 canonFree(M m,int&stab){ // canonical translate over the 12 isometries in an 11x11 box; stab = #isometries fixing it
 int q[64],r[64],n=0;for(;m;m&=m-1){int c=lo(m);q[n]=Q[c];r[n]=R[c];n++;} u128 best=~(u128)0,first=0;stab=0;
 for(int k=0;k<12;k++){int a[64],b[64],mq=99,mr=99;for(int i=0;i<n;i++){iso(k,q[i],r[i],a[i],b[i]);mq=min(mq,a[i]);mr=min(mr,b[i]);}
  u128 z=0;for(int i=0;i<n;i++)z|=(u128)1<<((a[i]-mq)*11+(b[i]-mr)); if(!k)first=z; if(z==first)stab++; if(z<best)best=z;} return best;}
int main(int c,char**v){N=atoi(v[1]); if(c>2)DFSMAX=atoi(v[2]); if(c>4){PART=atoi(v[3]);PI=atoi(v[4]);}
 auto t0=chrono::steady_clock::now(); if(N>=(1<<(RAD+1))){puts("n too large for radius");return 1;}
 for(int q=-RAD;q<=RAD;q++)for(int r=-RAD;r<=RAD;r++)if(dist(q,r)<=RAD){id[q+8][r+8]=NC;Q[NC]=q;R[NC++]=r;}
 for(int i=0;i<NC;i++){for(int d=0;d<6;d++){int a=Q[i]+DQ[d],b=R[i]+DR[d];if(dist(a,b)<=RAD)nb[i]|=(M)1<<id[a+8][b+8];} for(int k=0;k<12;k++){int a,b;iso(k,Q[i],R[i],a,b);perm[k][i]=id[a+8][b+8];}}
 for(int k=0;k<12;k++)for(int i=0;i<NC;i++)for(int x=0;x<256;x++)if(x>>(i&7)&1)T[k][i>>3][x]|=(M)1<<perm[k][i];
 for(int d=1;d<64;d++){int m=0;while((1<<m)<d)m++;need[d]=m;}
 S s{}; M o=(M)1<<id[8][8]; for(int i=0;i<PL;i++)if(N>>i&1)s[i]|=o; if(N==1)fin(o); else emit(s,o);
 size_t peak=0; while(!B.empty()){auto it=B.begin();auto k=it->first;Bucket b;swap(b,it->second);B.erase(it);b.compact();peak=max(peak,b.v.size());
  if(b.v.size()>200000){fprintf(stderr,"n=%d bucket demand %d x%d: %zu states, finals %zu, %.0fs\n",N,k.first,k.second,b.v.size(),F.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());}
  for(auto&s:b.v)step(s);}
 sort(F.begin(),F.end());F.erase(unique(F.begin(),F.end()),F.end()); size_t rooted=F.size();
 vector<u128> G; if(PART==1){G.reserve(rooted);u64 fixedDummy;int st;for(auto m:F)G.push_back(canonFree(m,st));vector<M>().swap(F);sort(G.begin(),G.end());G.erase(unique(G.begin(),G.end()),G.end());}
 u64 fx=0;for(auto z:G){int cnt=0;int q[64],r[64],n=0;for(int i=0;i<121;i++)if(z>>i&1){q[n]=i/11;r[n]=i%11;n++;}
  for(int k=0;k<12;k++){int a[64],b[64],mq=99,mr=99;for(int i=0;i<n;i++){iso(k,q[i],r[i],a[i],b[i]);mq=min(mq,a[i]);mr=min(mr,b[i]);}u128 y=0;for(int i=0;i<n;i++)y|=(u128)1<<((a[i]-mq)*11+(b[i]-mr));cnt+=y==z;} fx+=12/cnt;}
 rusage ru;getrusage(RUSAGE_SELF,&ru);
 printf("n=%d free=%zu fixed=%llu rootedclasses=%zu expanded=%llu made=%llu finals=%llu peakbucket=%zu sec=%.1f rssMB=%ld\n",N,G.size(),(unsigned long long)fx,rooted,(unsigned long long)expanded,(unsigned long long)made,(unsigned long long)finals,peak,chrono::duration<double>(chrono::steady_clock::now()-t0).count(),(long)(ru.ru_maxrss>>20));
 if(getenv("DUMP")){FILE*f=fopen(getenv("DUMP"),"w");for(auto z:G)fprintf(f,"%llx%016llx\n",(unsigned long long)(z>>64),(unsigned long long)z);fclose(f);}
}
