// Certified arithmetic for events2.cpp / life2.cpp. No decision rests on an unproved floating-point test:
//  * integers: 64 bit, every operation overflow-checked (abort on overflow)
//  * algebraic number s0 = root of an irreducible primitive m, isolated in ((p-1)/2^44,(p+1)/2^44); completeness by Sturm's theorem
//  * sign of q(s0): double evaluation with a proved error bound; if the bound does not decide, exact division by m; if m does not divide q
//    (so q(s0)!=0, m being irreducible), exact bisection with 1280-bit integers. Abort if still undecided.
#pragma once
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <map>
#include <set>
#include <deque>
#include <numeric>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <climits>
#include <chrono>
using namespace std; typedef long long ll; typedef uint64_t u64; typedef unsigned __int128 u128;
[[noreturn]] static void die(const char*s){printf("ABORT: %s\n",s);fflush(stdout);exit(9);}
static inline ll cm(ll a,ll b){ll r;if(__builtin_mul_overflow(a,b,&r))die("integer overflow *");return r;}
static inline ll ca(ll a,ll b){ll r;if(__builtin_add_overflow(a,b,&r))die("integer overflow +");return r;}
static inline ll cs(ll a,ll b){ll r;if(__builtin_sub_overflow(a,b,&r))die("integer overflow -");return r;}
static inline ll cabs_(ll a){if(a==LLONG_MIN)die("abs");return a<0?-a:a;}
const int CAP=12;
struct P{ll c[CAP];int d;P():d(-1){memset(c,0,sizeof c);}void nm(){while(d>=0&&!c[d])d--;}bool operator==(const P&o)const{return d==o.d&&!memcmp(c,o.c,sizeof c);}};
static P mk(ll a,ll b){P p;p.c[0]=a;p.c[1]=b;p.d=1;p.nm();return p;}
static P mul(const P&a,const P&b){P r;if(a.d<0||b.d<0)return r;if(a.d+b.d>=CAP)die("degree");for(int i=0;i<=a.d;i++)for(int j=0;j<=b.d;j++)r.c[i+j]=ca(r.c[i+j],cm(a.c[i],b.c[j]));r.d=a.d+b.d;return r;}
static void addm(P&r,const P&a,ll s){for(int i=0;i<=a.d;i++)r.c[i]=ca(r.c[i],cm(s,a.c[i]));r.d=max(r.d,a.d);r.nm();}
static ll cont(const P&p){ll g=0;for(int i=0;i<=p.d;i++)g=gcd(g,cabs_(p.c[i]));return g;}
static void prim(P&p){p.nm();ll g=cont(p);if(g>1)for(int i=0;i<=p.d;i++)p.c[i]/=g;}
static P negp(P p){for(int i=0;i<=p.d;i++)p.c[i]=cs(0,p.c[i]);return p;}
static bool divs(const P&a,const P&m,P&q){ // does the primitive m divide a over Z (= over Q, Gauss)?
  if(a.d<0){q=a;return true;}if(a.d<m.d)return false;P r=a;P z;z.d=a.d-m.d;for(int k=z.d;k>=0;k--){ll t=r.c[k+m.d];if(t%m.c[m.d])return false;t/=m.c[m.d];z.c[k]=t;if(t)for(int i=0;i<=m.d;i++)r.c[k+i]=cs(r.c[k+i],cm(t,m.c[i]));}
  for(int i=0;i<m.d;i++)if(r.c[i])return false;q=z;return true;}
static P pgcd(P a,P b){prim(a);prim(b);while(b.d>=0){if(b.d==0)return b;P r=a;while(r.d>=b.d){ll la=r.c[r.d],lb=b.c[b.d],g=gcd(cabs_(la),cabs_(lb)),x=lb/g,y=la/g;int k=r.d-b.d;for(int i=0;i<=r.d;i++)r.c[i]=cm(r.c[i],x);for(int i=0;i<=b.d;i++)r.c[i+k]=cs(r.c[i+k],cm(y,b.c[i]));prim(r);}a=b;b=r;}return a;}
static inline u64 mix(u64 h,u64 x){h^=x+0x9E3779B97F4A7C15ULL+(h<<6)+(h>>2);h*=0xBF58476D1CE4E5B9ULL;h^=h>>31;return h;}
struct PH{size_t operator()(const P&p)const{u64 h=p.d+5;for(int i=0;i<=p.d;i++)h=mix(h,(u64)p.c[i]);return h;}};
// ---- 1280-bit two's complement integers, only what is needed
struct Big{static const int L=20;u64 w[L];explicit Big(ll x=0){for(int i=0;i<L;i++)w[i]=x<0?~0ULL:0;w[0]=(u64)x;}
  void mulu(u64 m){u64 cy=0;for(int i=0;i<L;i++){u128 t=(u128)w[i]*m+cy;w[i]=(u64)t;cy=(u64)(t>>64);}}
  void add(const Big&o){u64 cy=0;for(int i=0;i<L;i++){u128 t=(u128)w[i]+o.w[i]+cy;w[i]=(u64)t;cy=(u64)(t>>64);}}
  int sgn()const{if(w[L-1]>>63)return -1;for(int i=0;i<L;i++)if(w[i])return 1;return 0;}};
static Big sh(ll c,int K,int times){Big b(c);for(int i=0;i<times;i++)b.mulu(1ULL<<K);return b;}
// 2^(K d) q(p/2^K); K<=62, d<=11: below 2^(63+4+62*11) < 2^1279
static Big bigEval(const P&q,ll p,int K){Big r(q.c[q.d]);for(int i=q.d-1;i>=0;i--){r.mulu((u64)p);r.add(sh(q.c[i],K,q.d-i));}return r;}
static int sgnDyExact(const P&q,ll p,int K){return q.d<0?0:bigEval(q,p,K).sgn();}
const int KB=44; const double DELTA=0x1p-43; // |s0-x| < 2^-44 (interval half width) + 2^-45 (rounding of p) < 2^-43
struct Alg{P m;double x;ll p;int ds;}; static vector<Alg> AL;
static ll nFast=0,nDiv=0,nBigSign=0; static double minMargin=1e300;
// value of q at x and a proved bound E for |computed - q(s0)|, s0 within del of x, 0<=x<=1:
// Horner error <= gamma_{2d} sum|c_i|x^i plus coefficient rounding (< 2^-48 relative for d<=11), mean value theorem: del*d*sum|c_i|; 1.01 covers the rounding of E itself
static inline double evE(const P&q,double x,double del,double&E){double r=0,s=0,l=0;for(int i=q.d;i>=0;i--){double c=(double)q.c[i],b=fabs(c);r=r*x+c;s=s*x+b;l+=b;}E=1.01*(0x1p-47*s+del*(q.d>0?q.d:0)*l);return r;}
static inline int fast(const P&q,const Alg&a){double E,v=evE(q,a.x,DELTA,E),f=fabs(v);if(f>E){nFast++;if(f<minMargin*E)minMargin=f/E;return v>0?1:-1;}return 0;}
static int bigSign(const P&q,const Alg&a){nBigSign++;ll lo=a.p-1,hi=a.p+1;ll l1=0;for(int i=0;i<=q.d;i++)l1=ca(l1,cabs_(q.c[i]));ll B=cm(l1,max(q.d,1));
  for(int K=KB+1;K<=62;K++){lo*=2;hi*=2;ll mid=lo+2;int s=sgnDyExact(a.m,mid,K);if(!s)return sgnDyExact(q,mid,K);if(s*a.ds<0)lo=mid;else hi=mid;
    ll c=lo+1;Big v=bigEval(q,c,K),b=sh(B,K,max(q.d-1,0));if(q.d==0)return v.sgn();Big u=v;u.add(b);if(u.sgn()<0)return -1;Big nb=sh(-B,K,q.d-1);v.add(nb);if(v.sgn()>0)return 1;}
  die("sign undecided");}
static bool isZero(const P&q,const Alg&a){if(q.d<0)return true;if(fast(q,a))return false;P z;nDiv++;return divs(q,a.m,z);}
static int sgnAt(const P&q,const Alg&a){if(q.d<0)return 0;int f=fast(q,a);if(f)return f;P z;nDiv++;if(divs(q,a.m,z))return 0;return bigSign(q,a);}
struct S3{signed char l,a,r;}; // signs just left of s0, at s0, just right of s0
static S3 sgn3(P q,const Alg&a){if(q.d<0)return{0,0,0};int k=0,s;while(true){s=fast(q,a);if(s)break;P z;nDiv++;if(divs(q,a.m,z)){q=z;k++;continue;}s=bigSign(q,a);break;}
  if(!k)return{(signed char)s,(signed char)s,(signed char)s};int R=(k&1)?s*a.ds:s,L=(k&1)?-s*a.ds:s;return{(signed char)L,0,(signed char)R};}
// sign at the dyadic number p/2^44
static int sgnDy(const P&q,ll p){if(q.d<0)return 0;double E,x=ldexp((double)p,-KB),v=evE(q,x,0,E);if(fabs(v)>E)return v>0?1:-1;return sgnDyExact(q,p,KB);}
// ---- roots
static int sturm01(const P&f){ // number of roots in (0,1], f squarefree with f(0),f(1) != 0
  vector<P> S={f};P g;for(int i=1;i<=f.d;i++)g.c[i-1]=cm(f.c[i],i);g.d=f.d-1;g.nm();S.push_back(g);
  while(S.back().d>0){P r=S[S.size()-2],b=S.back();while(r.d>=b.d){ll la=r.c[r.d],lb=b.c[b.d],h=gcd(cabs_(la),cabs_(lb)),x=cabs_(lb)/h,y=(lb<0?-1:1)*(la/h);int k=r.d-b.d;for(int i=0;i<=r.d;i++)r.c[i]=cm(r.c[i],x);for(int i=0;i<=b.d;i++)r.c[i+k]=cs(r.c[i+k],cm(y,b.c[i]));prim(r);}if(r.d<0)die("not squarefree");S.push_back(negp(r));}
  int v0=0,v1=0,l0=0,l1=0;for(auto&p:S){ll a=p.c[0],b=0;for(int i=0;i<=p.d;i++)b=ca(b,p.c[i]);if(a){int s=a>0?1:-1;if(l0&&s!=l0)v0++;l0=s;}if(b){int s=b>0?1:-1;if(l1&&s!=l1)v1++;l1=s;}}return v0-v1;}
static void approx(const P&p,vector<double>&o){int d=p.d;if(d<=0)return;if(d==1){double r=-(double)p.c[0]/p.c[1];if(r>0&&r<1)o.push_back(r);return;}
  P q;for(int i=1;i<=d;i++)q.c[i-1]=cm(p.c[i],i);q.d=d-1;vector<double> c;approx(q,c);vector<double> t={0};for(double x:c)t.push_back(x);t.push_back(1);double E;
  for(size_t i=0;i+1<t.size();i++){double a=t[i],b=t[i+1],fa=evE(p,a,0,E),fb=evE(p,b,0,E);if(fa*fb>=0)continue;for(int k=0;k<200;k++){double m=(a+b)/2;if(m<=a||m>=b)break;if((evE(p,m,0,E)<0)==(fa<0))a=m;else b=m;}o.push_back((a+b)/2);}}
static vector<ll> dv(ll x){x=cabs_(x);vector<ll> r;for(ll i=1;i<=x;i++)if(x%i==0)r.push_back(i);return r;}
// complete factorization over Z, degree <=4: rational root theorem, then all quadratic factors (|middle coefficient| <= 2*||p||_2 by Mignotte)
static void factor(P p,vector<P>&F){prim(p);if(p.d<=0)return;while(p.d>0&&p.c[0]==0){for(int i=0;i<p.d;i++)p.c[i]=p.c[i+1];p.c[p.d]=0;p.d--;}
  if(p.d<=0)return;if(p.d==1){F.push_back(p);return;}if(p.d>4)die("factor degree");
  for(ll q:dv(p.c[p.d]))for(ll a:dv(p.c[0]))for(int s=-1;s<=1;s+=2)if(gcd(a,q)==1){P l=mk(-s*a,q),z;if(divs(p,l,z)){F.push_back(l);factor(z,F);return;}}
  if(p.d==4)for(ll a:dv(p.c[4]))for(ll c0:dv(p.c[0]))for(int s=-1;s<=1;s+=2){ll c=s*c0,d=p.c[4]/a,f=p.c[0]/c,B=0;for(int i=0;i<=4;i++)B+=cabs_(p.c[i]);B=2*B+4;for(ll b=-B;b<=B;b++){ll t=p.c[3]-b*d;if(t%a)continue;ll e=t/a;if(b*f+c*e!=p.c[1]||a*f+b*e+c*d!=p.c[2])continue;P u;u.c[0]=c;u.c[1]=b;u.c[2]=a;u.d=2;P z;if(divs(p,u,z)){factor(u,F);factor(z,F);return;}}}
  F.push_back(p);}
static unordered_map<P,vector<int>,PH> RC,MC;
static const vector<int>& rootsOf(P p){ // ids of all roots in (0,1)
  prim(p);if(p.d>0&&p.c[p.d]<0)p=negp(p);auto it=RC.find(p);if(it!=RC.end())return it->second;vector<P> F;factor(p,F);vector<int> o;
  for(P f:F){if(f.c[f.d]<0)f=negp(f);auto j=MC.find(f);if(j==MC.end()){vector<int> ids;int want;if(f.d==1)want=(-f.c[0]>0&&-f.c[0]<f.c[1])?1:0;else want=sturm01(f);vector<double> x;approx(f,x);if((int)x.size()!=want)die("root count differs from Sturm");ll last=-5;
      for(double r:x){Alg a;a.m=f;a.x=r;a.p=llround(ldexp(r,KB));if(a.p-1<0||a.p+1>(1LL<<KB)||a.p-1<last)die("isolation");last=a.p+1;int s=sgnDyExact(f,a.p-1,KB),t=sgnDyExact(f,a.p+1,KB);if(s*t!=-1)die("no sign change");a.ds=t;ids.push_back(AL.size());AL.push_back(a);}
      j=MC.emplace(f,ids).first;}
    for(int i:j->second)o.push_back(i);}
  sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());return RC.emplace(p,o).first->second;}
// all isolating intervals pairwise disjoint => order of the numbers = order of their x
static ll checkOrder(){vector<ll> p;for(auto&a:AL)p.push_back(a.p);sort(p.begin(),p.end());ll g=LLONG_MAX;for(size_t i=0;i+1<p.size();i++)g=min(g,p[i+1]-p[i]);if(p.size()>1&&g<=2)die("isolating intervals overlap");return g;}
// exact Bernstein test: true => no root in [0,1]
static bool noRoot(const P&q){static const int C[5][5]={{1,0,0,0,0},{1,1,0,0,0},{1,2,1,0,0},{1,3,3,1,0},{1,4,6,4,1}},LC[5]={1,1,2,3,12};int d=q.d;if(d>4)die("bernstein degree");bool p=true,m=true;for(int k=0;k<=d;k++){ll b=0;for(int i=0;i<=k;i++)b=ca(b,cm(q.c[i],C[k][i]*(LC[d]/C[d][i])));if(b<=0)p=false;if(b>=0)m=false;}return p||m;}
static void selftest(){ // the slow paths, on numbers with known signs: x_k - y_k*sqrt2 has sign (-1)^(k+1)... Pell; s0=sqrt2-1
  P m;m.c[0]=-1;m.c[1]=2;m.c[2]=1;m.d=2;const Alg a=AL[rootsOf(m)[0]];ll x=1,y=1;int ok=0,big=0;for(int k=1;k<=24;k++){ // x^2-2y^2=(-1)^k ; x-y*sqrt2 = (x-y)-y*s0
    P q=mk(x-y,-y);ll b0=nBigSign;int s=sgnAt(q,a);if(s!=((k&1)?-1:1))die("selftest sign");big+=nBigSign>b0;ok++;P z=mul(q,m);if(sgnAt(z,a)!=0||!isZero(z,a))die("selftest zero");S3 t=sgn3(z,a);if(t.a||t.r!=s||t.l!=-s)die("selftest sides");ll X=x+2*y;y=x+y;x=X;}
  if(rootsOf(mk(-1,2)).size()!=1||sgnAt(mk(-1,2),AL[rootsOf(mk(-1,2))[0]])!=0)die("selftest half");printf("selftest ok: %d signs, %d of them by big integers\n",ok,big);nFast=nDiv=nBigSign=0;minMargin=1e300;}
