// SECOND PROGRAM, certified version of life.cpp. Shares the arithmetic (exact.h) and the game keys (model.h) with events2.cpp, not the method:
// no symmetry reduction by voters, no first/last bookkeeping. Every game realizable at s is the game of a face with a vertex in its closure, and every
// vertex lies on a curve U = kernel of 3 rows independent there. Follow every curve through all its cells (break points and the open gaps between them),
// list all games around the vertex, store the stretch of cells in which this curve shows the game; merge the stretches of all curves and look for holes.
#include "model.h"
#include <unordered_set>
static_assert(n==4||n==3);
struct KT{deque<Key> e;vector<uint32_t> t;KT(){t.assign(1<<16,0);}uint32_t id(const Key&k){if(e.size()*10>t.size()*6){t.assign(t.size()*2,0);for(size_t i=0;i<e.size();i++){size_t j=KyH()(e[i])&(t.size()-1);while(t[j])j=(j+1)&(t.size()-1);t[j]=i+1;}}
  size_t j=KyH()(k)&(t.size()-1);while(t[j]){if(e[t[j]-1]==k)return t[j]-1;j=(j+1)&(t.size()-1);}e.push_back(k);t[j]=e.size();return e.size()-1;}} T;
struct Rec{uint32_t g;int32_t lo,hi;};
static vector<Row> R;static int S,M;static vector<CR> cur;static vector<int> rnk;
static P sub(const P&a,const P&b){P x=a;addm(x,b,-1);return x;}
static void pushRoots(const P&q,vector<int>&o){if(q.d<=0||noRoot(q))return;for(int i:rootsOf(q))o.push_back(i);}
static void uniq(vector<int>&v){sort(v.begin(),v.end(),[](int a,int b){return AL[a].p<AL[b].p;});v.erase(unique(v.begin(),v.end()),v.end());}
static ll between(const vector<int>&b,size_t k){ll lo=k?AL[b[k-1]].p+1:0,hi=k<b.size()?AL[b[k]].p-1:(1LL<<KB);if(hi-lo<2)die("break points too close");return lo+(hi-lo)/2;}
// does the curve meet the closed ordered cone for some 0<s<1?
static bool meets(const Row&U){P f[n];int cs_=0;bool sure=false;for(int i=0;i<n;i++){f[i]=i+1<n?sub(U[i],U[i+1]):U[i];if(f[i].d>=0&&noRoot(f[i])){int s=f[i].c[0]>0?1:-1;if(cs_&&s!=cs_)sure=true;cs_=s;}}if(sure)return false;
  vector<int> b;for(auto&q:f)pushRoots(q,b);uniq(b);for(int i:b){int s=0;bool g=true;for(auto&q:f){int t=sgnAt(q,AL[i]);if(t){if(s&&t!=s)g=false;s=t;}}if(g&&s)return true;}
  for(size_t k=0;k<=b.size();k++){ll p=between(b,k);int s=0;bool g=true;for(auto&q:f){int t=sgnDy(q,p);if(t){if(s&&t!=s)g=false;s=t;}}if(g&&s)return true;}return false;}
struct CurveData{Row U;vector<P> q;vector<int> z,b;};
static void breaks(const CR&c,CurveData&D){D.U=unpack(c);D.q.resize(M);D.z.clear();D.b.clear();for(int r=0;r<M;r++){D.q[r]=dot(R[r],D.U);if(D.q[r].d<0)D.z.push_back(r);else pushRoots(D.q[r],D.b);}
  set<CR> ks;int m=D.z.size();auto kap=[&](const Row&c3){P g;for(auto&p:c3)if(p.d>=0)g=g.d<0?p:pgcd(g,p);if(g.d<=0)return;Row t;t[0]=g;if(ks.insert(pack(t)).second)pushRoots(g,D.b);};
  if constexpr(n==4){for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){ll q[6][3];minors2(R[D.z[i]],R[D.z[j]],q);for(int k=j+1;k<m;k++)kap(cof3(q,R[D.z[k]]));}}else for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)kap(cof({&R[D.z[i]],&R[D.z[j]]}));uniq(D.b);}
// directions (modulo w*, coordinate 0 kept fixed) along two independent tied rows, with the values of all tied rows on them
struct Ray{vector<P> v;};
static void rays(const vector<int>&z,vector<Ray>&o){o.clear();static Row e0;e0[0]=mk(1,0);set<CR> seen;int m=z.size();auto one=[&](Row D){if(zerov(D))return;primv(D);for(auto&p:D)if(p.d>=0){if(p.c[p.d]<0)for(auto&q:D)q=negp(q);break;}if(!seen.insert(pack(D)).second)return;Ray r;for(int i:z)r.v.push_back(dot(R[i],D));o.push_back(r);};
  if constexpr(n==4){for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){ll q[6][3];minors2(R[z[i]],R[z[j]],q);one(cof3(q,e0));}}else for(int i=0;i<m;i++)one(cof({&R[z[i]],&e0}));}
static ll nFace=0,nCell=0,nPt=0,nDefPt=0;
// all games of faces having the vertex in their closure. sg: signs of the score rows (tied ones are overwritten). false if the tied rows do not have full rank here
template<int W,class F> static bool star(const vector<int>&z,const vector<Ray>&ry,F sign,vector<signed char>&sg,vector<uint32_t>&out){out.clear();int m=z.size();Bs<W> ord,zero;memset(&ord,0,sizeof ord);memset(&zero,0,sizeof zero);for(int i=0;i<m;i++)if(z[i]>=S)ord.p[i>>6]|=1ULL<<(i&63);
  vector<Bs<W>> Y;unordered_set<Bs<W>,BH<W>> ys;bool any=false;for(auto&r:ry){Bs<W> b;memset(&b,0,sizeof b);bool nz=false;for(int i=0;i<m;i++){int s=sign(r.v[i]);if(s){nz=true;(s>0?b.p:b.q)[i>>6]|=1ULL<<(i&63);}}if(!nz)continue;any=true;Bs<W> c;memcpy(c.p,b.q,sizeof c.p);memcpy(c.q,b.p,sizeof c.p);
    for(auto*x:{&b,&c}){bool ok=true;for(int i=0;i<W;i++)if(x->q[i]&ord.p[i])ok=false;if(ok&&ys.insert(*x).second)Y.push_back(*x);}}
  if(!any)return false;
  static vector<int> tp;tp.clear();for(int r:z)if(r<S)for(int p:touch[r])tp.push_back(p);sort(tp.begin(),tp.end());tp.erase(unique(tp.begin(),tp.end()),tp.end());
  Key k0;k0.fill(0);{size_t j=0;for(int c=0;c<NP;c++){if(j<tp.size()&&tp[j]==c){j++;continue;}int t=tops(sg.data(),c);if(!t)die("no top");setp(k0,c,t);}}
  unordered_set<Bs<W>,BH<W>> fs;vector<Bs<W>> st={zero};fs.insert(zero);while(st.size()){Bs<W> x=st.back();st.pop_back();
    for(int i=0;i<m;i++)if(z[i]<S)sg[z[i]]=(x.p[i>>6]>>(i&63)&1)?1:(x.q[i>>6]>>(i&63)&1)?-1:0;Key k=k0;for(int c:tp){int t=tops(sg.data(),c);if(!t)die("no top");setp(k,c,t);}out.push_back(T.id(k));nFace++;
    for(auto&y:Y){Bs<W> t;for(int i=0;i<W;i++){u64 f=~(x.p[i]|x.q[i]);t.p[i]=x.p[i]|(y.p[i]&f);t.q[i]=x.q[i]|(y.q[i]&f);}if(fs.insert(t).second)st.push_back(t);}}
  sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return true;}
// memo of points: found by rounded coordinates, accepted only after the exact test of equality
struct Ent{uint32_t tag;int cu,ia;uint32_t len;size_t pos;};static vector<Ent> ET;static vector<uint32_t> lists;
int main(int ac,char**av){selftest();initModel();auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  R=SR;S=R.size();for(int i=0;i<n;i++){Row e;e[i]=mk(1,0);if(i+1<n)e[i+1]=mk(-1,0);R.push_back(e);}M=R.size();ET.assign(n==4?1<<24:1<<16,Ent{0,0,0,0,0});
  ll subs=0;{unordered_set<CR,CH> seen;auto feed=[&](Row u){subs++;if(zerov(u))return;primv(u);for(auto&p:u)if(p.d>=0){if(p.c[p.d]<0)for(auto&q:u)q=negp(q);break;}CR k=pack(u);if(seen.count(k)||!meets(u))return;seen.insert(k);cur.push_back(k);};
    for(int i=0;i<M;i++){for(int j=i+1;j<M;j++){if constexpr(n==4){ll q[6][3];minors2(R[i],R[j],q);for(int k=j+1;k<M;k++)feed(cof3(q,R[k]));}else feed(cof({&R[i],&R[j]}));}if(i%50==0)fprintf(stderr,"%.0fs row %d curves %zu\n",el(),i,cur.size());}}
  printf("subsets %lld, curves meeting the ordered cone %zu, time %.0f\n",subs,cur.size(),el());fflush(stdout);
  CurveData D;for(size_t c=0;c<cur.size();c++){breaks(cur[c],D);if((c&0xffff)==0)fprintf(stderr,"%.0fs pass1 %zu\n",el(),c);}
  ll g=checkOrder();size_t A=AL.size();{vector<int> o(A);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[](int a,int b){return AL[a].p<AL[b].p;});rnk.resize(A);for(size_t i=0;i<A;i++)rnk[o[i]]=i;}
  printf("candidate values %zu, closest two %.3e apart, time %.0f\n",A,ldexp((double)g,-KB),el());fflush(stdout);
  vector<Rec> out;size_t limit=50000000;auto compress=[&]{sort(out.begin(),out.end(),[](const Rec&a,const Rec&b){return a.g!=b.g?a.g<b.g:a.lo<b.lo;});size_t w=0;for(auto&r:out){if(w&&out[w-1].g==r.g&&r.lo<=out[w-1].hi+1){if(r.hi>out[w-1].hi)out[w-1].hi=r.hi;}else out[w++]=r;}out.resize(w);};
  vector<signed char> sg(M);vector<Ray> r0,r1;vector<uint32_t> gs;struct Live{uint32_t g;int lo;};vector<Live> live,nl;size_t pts=0;
  for(size_t c=0;c<cur.size();c++){breaks(cur[c],D);if(AL.size()!=A)die("new candidate in pass 2");rays(D.z,r0);live.clear();int prev=-1;size_t K=D.b.size();
    for(size_t k=0;k<=2*K;k++){bool pt=k&1;int lo,hi;if(pt)lo=hi=2*rnk[D.b[k/2]]+1;else{lo=k?2*rnk[D.b[k/2-1]]+2:0;hi=k/2<K?2*rnk[D.b[k/2]]:2*(int)A;}
      ll p=pt?0:between(D.b,k/2);const Alg*a=pt?&AL[D.b[k/2]]:nullptr;auto sign=[&](const P&q){return pt?sgnAt(q,*a):sgnDy(q,p);};
      int o=sign(D.U[0]);bool in=o!=0;for(int r=S;r<M&&in;r++)if(sign(D.q[r])*o<0)in=false;gs.clear();
      if(in){nCell++;double x=pt?a->x:ldexp((double)p,-KB),del=pt?DELTA:0,v[n],er[n],tot=0,Bd=0;for(int i=0;i<n;i++){if(D.U[i].d<0)v[i]=er[i]=0;else v[i]=evE(D.U[i],x,del,er[i]);tot+=v[i];Bd+=er[i]+fabs(v[i])*0x1p-42;}Bd*=1.01;
        bool done=false;u64 h0=0;if(pt){ll q[n];double f[n];int near=0;for(int i=0;i<n;i++){double y=v[i]/tot*1e9;q[i]=(ll)floor(y);f[i]=y-floor(y);if(f[i]<1e-3||f[i]>1-1e-3)near|=1<<i;}
          auto hash=[&](int b){u64 h=mix(91,D.b[k/2]);for(int i=0;i<n;i++)h=mix(h,(u64)(q[i]+((b>>i&1)?(f[i]<.5?-1:1):0)));return h;};h0=hash(0);
          auto look=[&](u64 h){size_t m=ET.size()-1,j=h&m;uint32_t tag=(uint32_t)(h>>32)|1;for(;ET[j].tag;j=(j+1)&m)if(ET[j].tag==tag&&ET[j].ia==D.b[k/2]){Row V=unpack(cur[ET[j].cu]);bool same=true;for(int i=1;i<n&&same;i++)same=isZero(sub(mul(D.U[i],V[0]),mul(D.U[0],V[i])),*a);if(same){gs.assign(lists.begin()+ET[j].pos,lists.begin()+ET[j].pos+ET[j].len);return true;}}return false;};
          done=look(h0);for(int b=near;b&&!done;b=(b-1)&near)done=look(hash(b));}
        if(!done){double cv[6]={1,-1,x,-x,1-x,x-1},tab[n][6];for(int i=0;i<n;i++)for(int e=0;e<6;e++)tab[i][e]=v[i]*cv[e];vector<int> z=D.z;for(int r=0;r<M;r++){if(D.q[r].d<0){sg[r]=0;continue;}int s=0;if(r<S){double d=0;for(int i=0;i<n;i++)d+=tab[i][codes_[r][i]];if(fabs(d)>Bd)s=d>0?1:-1;}if(!s)s=sign(D.q[r]);sg[r]=s*o;if(!s)z.push_back(r);}
          if(!pt&&z.size()!=D.z.size())die("tie inside a gap");if((int)z.size()>512)die("too many ties");const vector<Ray>*ry=&r0;if(z.size()!=D.z.size()){rays(z,r1);ry=&r1;}
          bool full=z.size()<=64?star<1>(z,*ry,sign,sg,gs):star<8>(z,*ry,sign,sg,gs);if(!full){if(!pt)die("curve is not a vertex in a gap");gs.clear();}
          if(pt){nPt++;if(!full)nDefPt++;if(++pts*10>ET.size()*6)die("point table full");size_t m=ET.size()-1,j=h0&m;while(ET[j].tag)j=(j+1)&m;ET[j]={(uint32_t)(h0>>32)|1,(int)c,D.b[k/2],(uint32_t)gs.size(),lists.size()};lists.insert(lists.end(),gs.begin(),gs.end());}}}
      // stretches: a game seen in the previous cell of this curve and in this one continues
      nl.clear();size_t i=0;for(uint32_t id:gs){while(i<live.size()&&live[i].g<id){out.push_back({live[i].g,live[i].lo,prev});i++;}if(i<live.size()&&live[i].g==id){nl.push_back(live[i]);i++;}else nl.push_back({id,lo});}while(i<live.size()){out.push_back({live[i].g,live[i].lo,prev});i++;}live.swap(nl);prev=hi;}
    for(auto&l:live)out.push_back({l.g,l.lo,prev});if(out.size()>limit){compress();if(out.size()>limit*3/4)limit=out.size()*3/2;}
    if((c&0xfff)==0)fprintf(stderr,"%.0fs curve %zu/%zu cells %lld points %lld games %zu records %zu lists %zu bigint %lld margin %.1f\n",el(),c,cur.size(),nCell,nPt,T.e.size(),out.size(),lists.size(),nBigSign,minMargin);}
  compress();ll holes=0,single=0,early=0,late=0;set<int> crit;int last=2*(int)A;size_t games=0;for(size_t i=0;i<out.size();i++){bool nw=!i||out[i-1].g!=out[i].g;if(nw)games++;else holes++;bool only=nw&&(i+1==out.size()||out[i+1].g!=out[i].g);if(only&&out[i].lo==out[i].hi&&(out[i].lo&1))single++;
    if(out[i].lo==0)early++;else crit.insert((out[i].lo-1)/2);if(out[i].hi==last)late++;else crit.insert(out[i].hi/2);}
  printf("RESULT2 games %zu (tables %zu), HOLES %lld, single-value games %lld, critical values %zu, next to 0: %lld, next to 1: %lld | cells %lld points %lld (not vertices %lld) faces %lld time %.0f\n",games,T.e.size(),holes,single,crit.size(),early,late,nCell,nPt,nDefPt,nFace,el());
  printf("certified signs: %lld by error bound (smallest value/bound %.3g), %lld exact divisions, %lld by big integers\n",nFast,minMargin,nDiv,nBigSign);
  const char*fn=ac>1?av[1]:"life2.bin";FILE*f=fopen(fn,"wb");for(auto&r:out){const Key&k=T.e[r.g];fwrite(&k,sizeof k,1,f);fwrite(&r.lo,4,1,f);fwrite(&r.hi,4,1,f);}fclose(f);
  vector<int> inv(A);for(size_t i=0;i<A;i++)inv[rnk[i]]=i;f=fopen((string(fn)+".alg").c_str(),"w");for(int i:inv){fprintf(f,"%.17g",AL[i].x);for(int j=0;j<=AL[i].m.d;j++)fprintf(f," %lld",AL[i].m.c[j]);fprintf(f,"\n");}fclose(f);}
