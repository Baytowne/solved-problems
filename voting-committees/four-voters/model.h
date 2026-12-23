// rows, profiles, full game keys (shared by events2.cpp and life2.cpp)
#pragma once
#include "exact.h"
#ifndef NV
#define NV 4
#endif
const int n=NV; typedef array<P,n> Row;
const int EA[6]={1,-1,0,0,1,-1},EB[6]={0,0,1,-1,-1,1},neg[6]={1,0,3,2,5,4};const int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
static vector<Row> SR;static vector<array<int,n>> codes_;
constexpr int powi(int b,int e){return e?b*powi(b,e-1):1;}
// A game is stored as the set of top-scoring alternatives (3 bits) at every profile whose first ballot is 012. By relabelling the alternatives this
// table and the full winner table determine each other, so equal keys <=> equal games.
const int NP=powi(6,n-1),KW=(NP+20)/21; typedef array<u64,KW> Key;
static array<int,3> prow[NP],psgn[NP];static vector<vector<int>> touch; // touch[r]: profiles using row r
struct KyH{size_t operator()(const Key&k)const{u64 h=17;for(u64 x:k)h=mix(h,x);return h;}};
static int dc(int rk,int h,int k){int ph=0,pk=0;for(int i=0;i<3;i++){if(perms[rk][i]==h)ph=i;if(perms[rk][i]==k)pk=i;}
  if(ph==0&&pk==2)return 0; if(ph==2&&pk==0)return 1; if(ph==1&&pk==2)return 2; if(ph==2&&pk==1)return 3; if(ph==0&&pk==1)return 4; return 5;}
static inline int tops(const signed char*sg,int c){int a=sg[prow[c][0]]*psgn[c][0],b=sg[prow[c][1]]*psgn[c][1],d=sg[prow[c][2]]*psgn[c][2];return (a>=0&&b>=0)|(a<=0&&d>=0)<<1|(b<=0&&d<=0)<<2;}
static inline void setp(Key&k,int c,int t){int w=c/21,s=3*(c%21);k[w]=(k[w]&~(7ULL<<s))|(u64)t<<s;}
static void initModel(){map<array<int,n>,int> id;int N=NP*6;for(int c=0;c<N;c++){array<int,n> v,w;int t=c;for(int i=n-1;i>=0;i--){v[i]=t%6;w[i]=neg[v[i]];t/=6;}if(!id.count(w)){id[v]=codes_.size();codes_.push_back(v);Row r;for(int i=0;i<n;i++)r[i]=mk(EA[v[i]],EB[v[i]]);SR.push_back(r);}}
  touch.resize(SR.size());for(int c=0;c<NP;c++){array<int,n> v;int t=c;for(int i=n-1;i>=0;i--){v[i]=t%6;t/=6;}int q=0;for(int h=0;h<3;h++)for(int k=h+1;k<3;k++){array<int,n> x,y;for(int i=0;i<n;i++){x[i]=dc(v[i],h,k);y[i]=neg[x[i]];}if(id.count(x)){prow[c][q]=id[x];psgn[c][q]=1;}else{prow[c][q]=id.at(y);psgn[c][q]=-1;}touch[prow[c][q]].push_back(c);q++;}}}
static P dot(const Row&r,const Row&u){P s;for(int i=0;i<n;i++)if(r[i].d>=0&&u[i].d>=0)addm(s,mul(r[i],u[i]),1);return s;}
static Row cof(const vector<const Row*>&r){map<int,P> M;M[0]=mk(1,0);for(auto*x:r){map<int,P> N;for(auto&kv:M)for(int j=0;j<n;j++)if(!(kv.first>>j&1)&&(*x)[j].d>=0){int s=__builtin_popcount(kv.first>>(j+1))&1?-1:1;addm(N[kv.first|1<<j],mul(kv.second,(*x)[j]),s);}M=N;}
  Row u;for(int j=0;j<n;j++){int S=((1<<n)-1)^(1<<j);auto it=M.find(S);if(it!=M.end())u[j]=((n-1-j)&1)?negp(it->second):it->second;}return u;}
static void primv(Row&u){P g;for(auto&p:u)if(p.d>=0)g=g.d<0?p:pgcd(g,p);if(g.d<0)return;prim(g);if(g.d>0)for(auto&p:u)if(p.d>=0){P z;if(!divs(p,g,z))die("gcd");p=z;}ll c=0;for(auto&p:u)c=gcd(c,cont(p));if(c>1)for(auto&p:u)for(int i=0;i<=p.d;i++)p.c[i]/=c;}
static bool zerov(const Row&u){for(auto&p:u)if(p.d>=0)return false;return true;}
static void minors2(const Row&A,const Row&B,ll q[6][3]){static const int PI[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};for(int i=0;i<6;i++){auto&a0=A[PI[i][0]].c,&a1=A[PI[i][1]].c,&b0=B[PI[i][0]].c,&b1=B[PI[i][1]].c;q[i][0]=a0[0]*b1[0]-a1[0]*b0[0];q[i][1]=a0[0]*b1[1]+a0[1]*b1[0]-a1[0]*b0[1]-a1[1]*b0[0];q[i][2]=a0[1]*b1[1]-a1[1]*b0[1];}} // entries in {-1,0,1}: no overflow possible
static Row cof3(const ll q[6][3],const Row&C){Row u;if constexpr(n==4){static const int IX[4][4]={{-1,0,1,2},{0,-1,3,4},{1,3,-1,5},{2,4,5,-1}};for(int z=0;z<4;z++){int j[3],k=0;for(int i=0;i<4;i++)if(i!=z)j[k++]=i;P s;for(int e=0;e<3;e++){int o1=j[e==0?1:0],o2=j[e==2?1:2];const ll*m=q[IX[o1][o2]];const ll*r=C[j[e]].c;int sg=((e==1)?-1:1)*((z&1)?-1:1);s.c[0]+=sg*m[0]*r[0];s.c[1]+=sg*(m[1]*r[0]+m[0]*r[1]);s.c[2]+=sg*(m[2]*r[0]+m[1]*r[1]);s.c[3]+=sg*m[2]*r[1];}s.d=3;s.nm();u[z]=s;}}return u;}
typedef array<int32_t,16> CR;struct CH{size_t operator()(const CR&c)const{u64 h=3;for(int x:c)h=mix(h,(u64)(int64_t)x);return h;}};
static CR pack(const Row&u){CR r;r.fill(0);for(int i=0;i<n;i++){if(u[i].d>3)die("curve degree");for(int k=0;k<=u[i].d;k++){if(cabs_(u[i].c[k])>INT32_MAX)die("curve coefficient");r[4*i+k]=u[i].c[k];}}return r;}
static Row unpack(const CR&r){Row u;for(int i=0;i<n;i++){for(int k=0;k<4;k++)u[i].c[k]=r[4*i+k];u[i].d=3;u[i].nm();}return u;}
template<int W> struct Bs{u64 p[W],q[W];bool operator==(const Bs&o)const{return !memcmp(this,&o,sizeof o);}};
template<int W> struct BH{size_t operator()(const Bs<W>&b)const{u64 h=5;for(int i=0;i<W;i++){h=mix(h,b.p[i]);h=mix(h,b.q[i]);}return h;}};
static int64_t cell(double x,int side){return ((int64_t)(x*(double)(1LL<<60))&~3LL)+side;}
