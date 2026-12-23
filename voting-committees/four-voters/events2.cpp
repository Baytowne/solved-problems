// Complete event enumeration, certified version of events.cpp (see exact.h for what "certified" means, model.h for the game keys).
// Every end point of a component of S_g shows up at a point (s0,w*) where a vertex curve U(s)=ker(n-1 rows) has its star of faces changed.
// L,P,R = games near w* just left of s0, at s0, just right of s0. L\P, R\P: g missing at s0. P\R, P\L: possible one-sided ends (superset of the true ones).
// S_g disconnected  =>  some first missing cell of g <= some last missing cell of g.
#include "model.h"
#include <unordered_set>
// ---- game table: full keys, compared word by word
struct GE{Key k;int64_t mn,mx,fm,lm,fx,ln;}; // min/max observed cell, first missing (min), last missing (max), latest end, earliest start
struct GT{deque<GE> e;vector<uint32_t> t;void init(){t.assign(1<<16,0);}
  GE& get(const Key&k){if(e.size()*10>t.size()*6){t.assign(t.size()*2,0);for(size_t i=0;i<e.size();i++){size_t j=KyH()(e[i].k)&(t.size()-1);while(t[j])j=(j+1)&(t.size()-1);t[j]=i+1;}}
    size_t j=KyH()(k)&(t.size()-1);while(t[j]){GE&g=e[t[j]-1];if(g.k==k)return g;j=(j+1)&(t.size()-1);}e.push_back(GE{k,INT64_MAX,INT64_MIN,INT64_MAX,INT64_MIN,INT64_MIN,INT64_MAX});t[j]=e.size();return e.back();}} T;
// ---- event processing
ll nFace=0,nEv=0,nBig=0,maxV=0,statV[8]={0},defic=0;
vector<signed char> bsg;
template<int W> static void proc(const Alg&a,const Row&U,vector<Row> V,const vector<int>&vid,int nord,int l){
  // V rows: score rows first (ids vid), then nord order rows (must be >=0), then possibly extras
  int ms=vid.size(),mo=ms+nord;if((int)V.size()+n>64*W)die("too many rows");
  Row el;el[l]=mk(1,0);
  // rank at s0 modulo w*
  auto pairs=[&](vector<Bs<W>>&Y){Y.clear();unordered_set<Bs<W>,BH<W>> seen;int m=V.size();vector<int> ix(n-2);
    auto one=[&](const vector<const Row*>&rs){vector<const Row*> r=rs;r.push_back(&el);Row D=cof(r);if(zerov(D))return;Bs<W> b;memset(&b,0,sizeof b);bool nz=false;for(int k=0;k<m;k++){int s=sgnAt(dot(V[k],D),a);if(s>0)b.p[k>>6]|=1ULL<<(k&63),nz=true;else if(s<0)b.q[k>>6]|=1ULL<<(k&63),nz=true;}if(!nz)return;Bs<W> c;memcpy(c.p,b.q,sizeof b.p);memcpy(c.q,b.p,sizeof b.p);if(seen.insert(b).second)Y.push_back(b);if(seen.insert(c).second)Y.push_back(c);};
    if constexpr(n==3)for(int i=0;i<m;i++)one({&V[i]});else for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)one({&V[i],&V[j]});};
  vector<Bs<W>> Yp;pairs(Yp);
  auto addExtras=[&]{defic++;for(int i=0;i<n;i++)if(i!=l){Row t;t[i]=U[l];t[l]=U[i];t[l]=negp(t[l]);V.push_back(t);}};
  if(Yp.empty()){addExtras();pairs(Yp);}
  Bs<W> score;memset(&score,0,sizeof score);for(int i=0;i<ms;i++)score.p[i>>6]|=1ULL<<(i&63);Bs<W> ord;memset(&ord,0,sizeof ord);for(int i=ms;i<mo;i++)ord.p[i>>6]|=1ULL<<(i&63);
  auto okay=[&](const Bs<W>&b){for(int i=0;i<W;i++)if(b.q[i]&ord.p[i])return false;return true;};
  typedef unordered_set<Bs<W>,BH<W>> BS;
  // all faces having v in their closure: compositions of v with the cocircuits Y of the local (central) arrangement of the rows vanishing at v
  auto close=[&](const Bs<W>&v,const vector<Bs<W>>&Y,BS&out){if(!okay(v))return;vector<Bs<W>> yy;for(auto&y:Y)if(okay(y))yy.push_back(y);
    BS s;vector<Bs<W>> st={v};s.insert(v);while(st.size()){Bs<W> x=st.back();st.pop_back();for(auto&y:yy){Bs<W> t;for(int i=0;i<W;i++){u64 f=~(x.p[i]|x.q[i]);t.p[i]=x.p[i]|(y.p[i]&f);t.q[i]=x.q[i]|(y.q[i]&f);}if(okay(t)&&s.insert(t).second)st.push_back(t);}}
    for(auto x:s){for(int i=0;i<W;i++)x.p[i]&=score.p[i],x.q[i]&=score.p[i];out.insert(x);}};
  // (a y with a negative order sign on zeros of x is never needed: a face in the closed cone is a composition of cocircuits conformal to it)
  BS F[3];Bs<W> zero;memset(&zero,0,sizeof zero);close(zero,Yp,F[1]);
  auto put=[&](Bs<W>&b,int i,int x){if(x>0)b.p[i>>6]|=1ULL<<(i&63);else if(x<0)b.q[i>>6]|=1ULL<<(i&63);};
  unordered_set<CR,CH> sc;
  auto vertex=[&](Row c){primv(c);for(auto&p:c)if(p.d>=0){if(p.c[p.d]<0)for(auto&q:c)q=negp(q);break;}
    if(!sc.insert(pack(c)).second)return;
    if(isZero(c[l],a))return;for(int i=0;i<n;i++)if(i!=l){P x=mul(c[i],U[l]);addm(x,mul(c[l],U[i]),-1);if(!isZero(x,a))return;}
    int sg=sgnAt(c[l],a);Bs<W> Lv,Rv;memset(&Lv,0,sizeof Lv);memset(&Rv,0,sizeof Rv);vector<int> z;
    auto doRow=[&](int i){P q=dot(V[i],c);if(q.d<0){z.push_back(i);return;}S3 t=sgn3(q,a);put(Lv,i,t.l*sg);put(Rv,i,t.r*sg);};
    for(int i=ms;i<mo;i++)doRow(i);bool okL=okay(Lv),okR=okay(Rv);if(!okL&&!okR)return;for(int i=0;i<ms;i++)doRow(i);
    BS sl,sr;vector<Bs<W>> Yl,Yr;auto one=[&](const vector<const Row*>&r){Row D=cof(r);if(zerov(D))return;Bs<W> b[2],e[2];memset(b,0,sizeof b);bool nz=false;for(int i:z){P q=dot(V[i],D);if(q.d<0)continue;nz=true;S3 t=sgn3(q,a);put(b[0],i,t.l);put(b[1],i,t.r);}if(!nz)return;
      for(int u=0;u<2;u++){memcpy(e[u].p,b[u].q,sizeof e[u].p);memcpy(e[u].q,b[u].p,sizeof e[u].p);auto&S=u?sr:sl;auto&Y=u?Yr:Yl;if(S.insert(b[u]).second)Y.push_back(b[u]);if(S.insert(e[u]).second)Y.push_back(e[u]);}};
    int m=z.size();if constexpr(n==3)for(int i=0;i<m;i++)one({&V[z[i]],&el});else for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)one({&V[z[i]],&V[z[j]],&el});
    if(okL)close(Lv,Yl,F[0]);if(okR)close(Rv,Yr,F[2]);};
  if constexpr(n==3){for(int i=0;i<mo;i++)for(int j=i+1;j<mo;j++){Row c=cof({&V[i],&V[j]});if(!zerov(c))vertex(c);}}
  else for(int i=0;i<mo;i++)for(int j=i+1;j<mo;j++){ll q[6][3];minors2(V[i],V[j],q);bool nz=false;for(auto&x:q)for(ll y:x)if(y)nz=true;if(!nz)continue;for(int k=j+1;k<mo;k++){Row c=cof3(q,V[k]);if(!zerov(c))vertex(c);}}
  // games, as full tables
  static vector<int> tp;tp.clear();for(int id:vid)for(int c:touch[id])tp.push_back(c);sort(tp.begin(),tp.end());tp.erase(unique(tp.begin(),tp.end()),tp.end());
  Key k0;k0.fill(0);{size_t j=0;for(int c=0;c<NP;c++){if(j<tp.size()&&tp[j]==c){j++;continue;}int t=tops(bsg.data(),c);if(!t)die("no top alternative");setp(k0,c,t);}}
  static vector<Key> G[3];for(int s=0;s<3;s++){G[s].clear();for(auto&x:F[s]){for(int i=0;i<ms;i++)bsg[vid[i]]=(x.p[i>>6]>>(i&63)&1)?1:(x.q[i>>6]>>(i&63)&1)?-1:0;Key k=k0;for(int c:tp){int t=tops(bsg.data(),c);if(!t)die("no top alternative");setp(k,c,t);}G[s].push_back(k);nFace++;}sort(G[s].begin(),G[s].end());G[s].erase(unique(G[s].begin(),G[s].end()),G[s].end());}
  auto has=[&](int s,const Key&h){return binary_search(G[s].begin(),G[s].end(),h);};
  for(int s=0;s<3;s++)for(const Key&h:G[s]){GE&g=T.get(h);int64_t c=cell(a.x,s);g.mn=min(g.mn,c);g.mx=max(g.mx,c);
    auto end=[&](int64_t x){g.fm=min(g.fm,x);g.fx=max(g.fx,x);};auto start=[&](int64_t x){g.lm=max(g.lm,x);g.ln=min(g.ln,x);};
    if(s==0&&!has(1,h))end(cell(a.x,1));if(s==1&&!has(2,h))end(cell(a.x,2));if(s==2&&!has(1,h))start(cell(a.x,1));if(s==1&&!has(0,h))start(cell(a.x,0));}
}
// ---- points (s0,w*) already done. The hash of rounded coordinates only chooses where to look; two points are merged only after the exact test
// S_i T_0 = S_0 T_i at s0 for all i (S_0,T_0 are the largest coordinates, hence non-zero). A point missed by the rounding would merely be processed twice.
vector<CR> CU;
struct Ent{uint32_t tag;int cu,ia;uint8_t o[4];};static vector<Ent> ET;static size_t etN=0;static ll nSame=0;
static u64 etHash(int ia,const ll*q){u64 h=mix(91,ia);for(int i=0;i<n;i++)h=mix(h,(u64)q[i]);return h;}
static bool samePoint(const Alg&a,const Row&S,const Ent&e){Row U=unpack(CU[e.cu]);const P&T0=U[e.o[0]];for(int i=1;i<n;i++){P x=mul(S[i],T0);addm(x,mul(S[0],U[e.o[i]]),-1);if(!isZero(x,a))return false;}return true;}
static bool findPt(const Alg&a,int ia,const Row&S,u64 h){size_t M=ET.size()-1,j=h&M;uint32_t tag=(uint32_t)(h>>32)|1;while(ET[j].tag){if(ET[j].tag==tag&&ET[j].ia==ia&&samePoint(a,S,ET[j]))return true;j=(j+1)&M;}return false;}
static void event(int cu,int ia,const Row&U0){
  const Alg&a=AL[ia];int sg=0,sn[n];for(int i=0;i<n;i++){sn[i]=sgnAt(U0[i],a);if(sn[i]){if(sg&&sn[i]!=sg)return;sg=sn[i];}}
  if(!sg)die("curve vector vanishes");Row U=U0;if(sg<0)for(auto&p:U)p=negp(p);
  int o[4]={0,1,2,3};for(int i=1;i<n;i++)for(int j=i;j>0;j--){P x=U[o[j]];addm(x,U[o[j-1]],-1);if(sgnAt(x,a)>0)swap(o[j],o[j-1]);else break;} // exact sort, decreasing at s0
  Row S;double v[n],er[n],tot=0;for(int i=0;i<n;i++){S[i]=U[o[i]];if(S[i].d<0){v[i]=er[i]=0;}else v[i]=evE(S[i],a.x,DELTA,er[i]);tot+=v[i];}
  ll q[n];double f[n];int near=0;for(int i=0;i<n;i++){double y=v[i]/tot*1e9;q[i]=(ll)floor(y);f[i]=y-floor(y);if(f[i]<1e-3||f[i]>1-1e-3)near|=1<<i;}
  u64 h0=etHash(ia,q);if(findPt(a,ia,S,h0)){nSame++;return;}
  for(int b=near;b;b=(b-1)&near){ll z[n];for(int i=0;i<n;i++)z[i]=q[i]+((b>>i&1)?(f[i]<.5?-1:1):0);if(findPt(a,ia,S,etHash(ia,z))){nSame++;return;}}
  if(etN*10>ET.size()*6)die("point table full");{size_t M=ET.size()-1,j=h0&M;while(ET[j].tag)j=(j+1)&M;Ent e;e.tag=(uint32_t)(h0>>32)|1;e.cu=cu;e.ia=ia;for(int i=0;i<4;i++)e.o[i]=o[i];ET[j]=e;etN++;}
  // rows vanishing at (s0,w*): |c|<=1 and |error of c|<=2^-43+2^-52, so the row value is known up to Bd
  double x=a.x,cv[6]={1,-1,x,-x,1-x,x-1},tab[n][6],Bd=0;for(int i=0;i<n;i++){Bd+=er[i]+fabs(v[i])*0x1p-42;for(int c=0;c<6;c++)tab[i][c]=v[i]*cv[c];}Bd*=1.01;
  vector<int> vid;int R=SR.size();bsg.resize(R);for(int r=0;r<R;r++){double d=0;for(int i=0;i<n;i++)d+=tab[i][codes_[r][i]];if(fabs(d)>Bd){bsg[r]=d>0?1:-1;continue;}int s=sgnAt(dot(SR[r],S),a);bsg[r]=s;if(!s)vid.push_back(r);}
  vector<Row> ord;for(int i=0;i<n;i++){Row e;e[i]=mk(1,0);if(i<n-1)e[i+1]=mk(-1,0);if(isZero(dot(e,S),a))ord.push_back(e);}
  nEv++;int m=vid.size()+ord.size();maxV=max(maxV,(ll)m);statV[m<=4?0:m<=6?1:m<=10?2:m<=20?3:m<=40?4:m<=80?5:m<=160?6:7]++;
  vector<Row> V;for(int r:vid)V.push_back(SR[r]);for(auto&e:ord)V.push_back(e);
  if(m<=56)proc<1>(a,S,V,vid,ord.size(),0);else proc<8>(a,S,V,vid,ord.size(),0);
}
int main(int ac,char**av){selftest();T.init();initModel();ET.assign(n==4?1<<24:1<<16,Ent{0,0,0,{0,0,0,0}});double tl=ac>2?atof(av[2]):1e9;const char*out=ac>1?av[1]:"games.bin";auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  // all rows incl. w_i=w_j and w_i=0
  vector<Row> A=SR;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){Row r;r[i]=mk(1,0);r[j]=mk(-1,0);A.push_back(r);}for(int i=0;i<n;i++){Row r;r[i]=mk(1,0);A.push_back(r);}
  int M=A.size();vector<int> orb(M);{map<vector<vector<ll>>,int> om;for(int r=0;r<M;r++){vector<vector<ll>> x,y;for(auto&p:A[r]){x.push_back({p.c[0],p.c[1]});y.push_back({-p.c[0],-p.c[1]});}sort(x.begin(),x.end());sort(y.begin(),y.end());auto k=min(x,y);if(!om.count(k)){int z=om.size();om[k]=z;}orb[r]=om[k];}printf("rows %d orbits %zu\n",M,om.size());}
  vector<int> rep;{set<int> s;for(int r=0;r<M;r++)if(s.insert(orb[r]).second)rep.push_back(r);}
  // curves
  unordered_map<CR,int,CH> cid;vector<P> KP;map<vector<ll>,int> KI;vector<u64> CK;unordered_set<u64> cks;ll tr=0;
  auto addc=[&](Row u){ // returns nothing; canonicalize
    P kap;for(auto&p:u)if(p.d>=0)kap=kap.d<0?p:pgcd(kap,p);if(kap.d<0)return;prim(kap);primv(u);
    auto lt=[](const P&a,const P&b){if(a.d!=b.d)return a.d<b.d;for(int i=a.d;i>=0;i--)if(a.c[i]!=b.c[i])return a.c[i]<b.c[i];return false;};
    Row x=u,y=u;for(auto&p:y)p=negp(p);sort(x.begin(),x.end(),lt);sort(y.begin(),y.end(),lt);bool sw=false;for(int i=0;i<n;i++){if(lt(y[i],x[i])){sw=true;break;}if(lt(x[i],y[i]))break;}if(sw)x=y;
    CR k=pack(x);auto it=cid.find(k);int c;if(it==cid.end()){c=CU.size();cid[k]=c;CU.push_back(k);}else c=it->second;
    if(kap.d>0){if(kap.c[kap.d]<0)kap=negp(kap);vector<ll> kk(kap.c,kap.c+kap.d+1);auto z=KI.emplace(kk,KP.size());if(z.second)KP.push_back(kap);cks.insert((u64)c<<20|z.first->second);}};
  for(int a:rep){for(int b=0;b<M;b++){if(b==a||orb[b]<orb[a])continue;if constexpr(n==3){tr++;addc(cof({&A[a],&A[b]}));}else{
      ll q[6][3];minors2(A[a],A[b],q);for(int c=b+1;c<M;c++){if(c==a||orb[c]<orb[a])continue;tr++;Row u=cof3(q,A[c]);addc(u);}}}
    fprintf(stderr,"%.0fs rep %d subsets %lld curves %zu\n",el(),a,tr,CU.size());}
  {unordered_map<CR,int,CH>().swap(cid);}if(KP.size()>=(1u<<20))die("link id");CK.assign(cks.begin(),cks.end());{unordered_set<u64>().swap(cks);}sort(CK.begin(),CK.end());printf("degeneracy polynomials %zu, curve links %zu\n",KP.size(),CK.size());size_t kp=0;
printf("subsets %lld curves %zu time %.0f\n",tr,CU.size(),el());fflush(stdout);
  // sweep
  ll valid=0,ce=0;bool complete=true;for(size_t c=0;c<CU.size();c++){if(el()>tl){complete=false;printf("TIME LIMIT at curve %zu\n",c);break;}
    const Row U=unpack(CU[c]);vector<int> kl;while(kp<CK.size()&&(CK[kp]>>20)==c)kl.push_back(CK[kp++]&0xfffff);vector<int> pts;for(auto&p:U)if(p.d>0)for(int i:rootsOf(p))pts.push_back(i);
    // between consecutive roots of the coordinates all signs are constant: test one dyadic number strictly between the isolating intervals
    vector<ll> br={-1};for(int i:pts)br.push_back(AL[i].p);br.push_back((1LL<<KB)+1);sort(br.begin(),br.end());br.erase(unique(br.begin(),br.end()),br.end());
    bool ok=false;for(size_t i=0;i+1<br.size();i++){ll lo=br[i]+1,hi=br[i+1]-1;if(hi-lo<2)die("roots too close");ll mid=lo+(hi-lo)/2;int s=0;bool g=true;for(auto&p:U)if(p.d>=0){int t=sgnDy(p,mid);if(!t)die("zero between roots");if(s&&t!=s){g=false;break;}s=t;}if(g)ok=true;}
    vector<int> E;
    if(ok){valid++;
      for(auto&r:A){P q=dot(r,U);if(q.d<=0)continue;
        if(noRoot(q))continue;for(int i:rootsOf(q))E.push_back(i);}
      for(int k:kl)for(int i:rootsOf(KP[k]))E.push_back(i);}
    else for(int i:pts)E.push_back(i); // may still touch the simplex at isolated points
    sort(E.begin(),E.end());E.erase(unique(E.begin(),E.end()),E.end());ce+=E.size();for(int i:E)event(c,i,U);
    if((c&0xfff)==0)fprintf(stderr,"%.0fs curve %zu/%zu valid %lld curve-events %lld points %lld games %zu margin %.1f bigint %lld\n",el(),c,CU.size(),valid,ce,nEv,T.e.size(),minMargin,nBigSign);}
  ll g=checkOrder();
  printf("complete=%d curves meeting the cone %lld, curve-events %lld (accepted repeats %lld), points %lld, candidate values %zu (closest two %.3e apart), games %zu, faces %lld, maxV %lld, deficient %lld, time %.0f\n",complete,valid,ce,nSame,nEv,AL.size(),ldexp((double)g,-KB),T.e.size(),nFace,maxV,defic,el());
  printf("certified signs: %lld by error bound (smallest value/bound %.3g), %lld exact divisions, %lld by big integers\n",nFast,minMargin,nDiv,nBigSign);
  printf("points by number of tied rows (<=4,6,10,20,40,80,160,more):");for(ll x:statV)printf(" %lld",x);puts("");
  ll cand=0,pt=0,start0=0,end1=0,bad=0;const int64_t INF=1LL<<62;vector<int64_t> crit;unordered_set<u64> hs;hs.reserve(T.e.size());
  auto LO=[&](const GE&g){return g.ln<g.mn?g.ln:-1;};auto HI=[&](const GE&g){return g.fx>g.mx?g.fx:INF;};
  for(auto&g:T.e){if(g.fm<=g.lm)cand++;int64_t lo=LO(g),hi=HI(g);if(!(lo<g.mn&&g.mx<hi))bad++;if(g.mn==g.mx&&(g.mn&3)==1&&lo==g.mn-1&&hi==g.mn+1)pt++;if(lo<0)start0++;else crit.push_back(lo&~3LL);if(hi==INF)end1++;else crit.push_back(hi&~3LL);hs.insert(KyH()(g.k));}
  sort(crit.begin(),crit.end());crit.erase(unique(crit.begin(),crit.end()),crit.end());
  printf("RESULT games %zu, GAPS (suspects) %lld, single-value games %lld, critical values %zu, next to 0: %lld, next to 1: %lld, inconsistent %lld, distinct 64-bit hashes %zu\n",T.e.size(),cand,pt,crit.size(),start0,end1,bad,hs.size());
  const char*rs[]={"200/2003","601/2003","801/2003","1102/2003","1402/2003","1603/2003","1803/2003","1/2","4/5","1/3","1/10","3/7"};for(auto r:rs){ll p,q;sscanf(r,"%lld/%lld",&p,&q);int64_t c=-1;double x=(double)p/q;for(auto&a:AL){if(a.m.d==1&&a.m.c[1]*p+a.m.c[0]*q==0)c=cell(a.x,1);else if(fabs(a.x-x)<1e-11)die("rational too close to a candidate");}if(c<0)c=cell(x,1);ll k=0;for(auto&g:T.e)k+=LO(g)<c&&c<HI(g);printf("N(%s) = %lld\n",r,k);}
  FILE*f=fopen(out,"wb");for(auto&g:T.e)if(fwrite(&g,sizeof g,1,f)!=1)die("write");fclose(f);
  f=fopen((string(out)+".alg").c_str(),"w");for(auto&a:AL){fprintf(f,"%.17g",a.x);for(int i=0;i<=a.m.d;i++)fprintf(f," %lld",a.m.c[i]);fprintf(f,"\n");}fclose(f);
  f=fopen((string(out)+".crit").c_str(),"w");for(auto c:crit)fprintf(f,"%.17g\n",(double)c/(double)(1LL<<60));fclose(f);
}
