// Same last-merge generation on the radius-6 ball (127 cells, 128-bit masks): covers size 32 (depth 5),
// repeats every smaller size, and checks that no set of size 33..64 exists (hence none larger).
// ./gen128 KMAX OUTFILE32   Own bit layout (row by row, not rings), own geometry code.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <chrono>
#include <sys/resource.h>
using namespace std;typedef unsigned __int128 W;typedef unsigned long long U;
const int Q=6,D[6][2]={{1,0},{0,1},{-1,1},{-1,0},{0,-1},{1,-1}};
int n=0,X[127],Y[127],I[40][40],root;
int idx(int x,int y){return abs(x)<=Q&&abs(y)<=Q&&abs(x+y)<=Q?I[x+20][y+20]:-1;}
struct T{W t[16][256];void build(int*m){for(int b=0;b<16;b++)for(int v=0;v<256;v++){W r=0;for(int i=0;i<8;i++)if((v>>i&1)&&b*8+i<n&&m[b*8+i]>=0)r|=(W)1<<m[b*8+i];t[b][v]=r;}}
  W operator()(W s)const{W r=0;for(int b=0;b<16;b++)r|=t[b][(int)(s>>(8*b))&255];return r;}};
T G[12],Sh[127];int M[12][2][2];
int pc(W x){return __builtin_popcountll((U)x)+__builtin_popcountll((U)(x>>64));}
W canon(W s){W b=~(W)0;for(int g=0;g<12;g++)b=min(b,G[g](s));return b;}
W L[3][13];
W freeform(W s,int&o){int lo[3],hi[3];for(int a=0;a<3;a++){lo[a]=0;while(!(s&L[a][lo[a]]))lo[a]++;hi[a]=12;while(!(s&L[a][hi[a]]))hi[a]--;lo[a]-=Q;hi[a]-=Q;}
  int cd[127],nc=0;for(int c=0;c<n;c++){int v[3]={X[c],Y[c],-X[c]-Y[c]};bool ok=1;for(int a=0;a<3;a++)ok&=v[a]>=hi[a]-Q&&v[a]<=lo[a]+Q;if(ok)cd[nc++]=c;}
  // every admissible centre is within Q of the root, because the root belongs to s, so none is missed
  W im[12];for(int g=0;g<12;g++){int bk=1<<30,bc=0;for(int j=0;j<nc;j++){int x=X[cd[j]],y=Y[cd[j]],k=(M[g][0][0]*x+M[g][0][1]*y)*100+M[g][1][0]*x+M[g][1][1]*y;if(k<bk)bk=k,bc=cd[j];}im[g]=G[g](Sh[bc](s));}
  sort(im,im+12);o=unique(im,im+12)-im;return im[0];}
struct Set{vector<W>t;size_t n=0,m;Set():t(1<<16),m((1<<16)-1){}static size_t h(W x){U a=(U)x*0x9E3779B97F4A7C15ull^((U)(x>>64)+0x1234567)*0xC2B2AE3D27D4EB4Full;return a^a>>29;}
  bool raw(W x){size_t i=h(x)&m;while(t[i]){if(t[i]==x)return 0;i=(i+1)&m;}t[i]=x;return 1;}
  void put(W x){if(raw(x)&&++n*10>t.size()*7){vector<W>o(t.size()*2);o.swap(t);m=t.size()-1;for(W y:o)if(y)raw(y);}}};
struct J{vector<vector<W>>L;void build(vector<W>&v){sort(v.begin(),v.end());L.clear();L.push_back(v);while(L.back().size()>1){vector<W>q;auto&p=L.back();for(size_t i=0;i<p.size();i+=8){W a=~(W)0;for(size_t j=i;j<min(p.size(),i+8);j++)a&=p[j];q.push_back(a);}L.push_back(q);}}
  template<class F>void run(int l,size_t i,W a,F&f){if(L[l][i]&a)return;if(!l)return f(L[0][i]);for(size_t j=i*8;j<min(L[l-1].size(),i*8+8);j++)run(l-1,j,a,f);}};
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int main(int c,char**v){int K=atoi(v[1]);for(int x=-Q;x<=Q;x++)for(int y=-Q;y<=Q;y++){I[x+20][y+20]=-1;if(abs(x+y)<=Q){X[n]=x;Y[n]=y;I[x+20][y+20]=n++;}}
  root=idx(0,0);if(n!=127)return 1;
  for(int g=0;g<12;g++){int a[2][2]={{1,0},{0,1}};for(int e=0;e<2;e++){int x=a[e][0],y=a[e][1];if(g>=6)swap(x,y);for(int i=0;i<g%6;i++){int t=x+y;x=-y;y=t;}M[g][0][e]=x;M[g][1][e]=y;}
    int m[127];for(int i=0;i<n;i++)m[i]=idx(M[g][0][0]*X[i]+M[g][0][1]*Y[i],M[g][1][0]*X[i]+M[g][1][1]*Y[i]);G[g].build(m);}
  for(int s=0;s<n;s++){int m[127];for(int i=0;i<n;i++)m[i]=idx(X[i]-X[s],Y[i]-Y[s]);Sh[s].build(m);}
  for(int i=0;i<n;i++){L[0][X[i]+Q]|=(W)1<<i;L[1][Y[i]+Q]|=(W)1<<i;L[2][-X[i]-Y[i]+Q]|=(W)1<<i;}
  vector<vector<W>>R(65);vector<J>Z(33);R[1]={(W)1<<root};double t0=now();
  // cells of the ring around the root adjacent to D[0], used to keep only sets whose neighbour on that side is free
  puts("size rooted_reps rooted_all free fixed maxroots roots_with_free_neighbour merges seconds peakMB");
  for(int k=1;k<=K;k++){double t=now();U mg=0;Set H;
    if(k>1){for(int b=max(1,k-32);b<=k/2;b++)if(R[b].size()&&R[k-b].size())for(W a0:R[k-b]){W u[6];for(int g=0;g<6;g++)u[g]=G[g](a0);sort(u,u+6);int m=unique(u,u+6)-u;
        for(int i=0;i<m;i++)if(!(u[i]>>idx(1,0)&1)){W a=u[i];auto f=[&](W z){mg++;H.put(canon(a|z));};if(Z[b].L.size()&&Z[b].L[0].size())Z[b].run(Z[b].L.size()-1,0,a,f);}}
      for(W x:H.t)if(x)R[k].push_back(x);vector<W>().swap(H.t);sort(R[k].begin(),R[k].end());}
    U all=0,open=0;vector<W>z;bool keep=k<=32&&2*k<=K;
    for(W a:R[k]){if(pc(a)!=k){puts("size error");return 1;}W im[12];for(int g=0;g<12;g++)im[g]=G[g](a);sort(im,im+12);int m=unique(im,im+12)-im;all+=m;bool op=0;
      for(int i=0;i<m;i++)if(!(im[i]>>idx(-1,0)&1)){op=1;if(keep){W q=Sh[idx(-1,0)](im[i]);if(pc(q)!=k){puts("lost cell");return 1;}z.push_back(q);}}open+=op;}
    if(keep)Z[k].build(z);
    vector<pair<W,int>>F;F.reserve(R[k].size());for(W a:R[k]){int o;W f=freeform(a,o);F.push_back({f,o});}sort(F.begin(),F.end());
    U fr=0,fx=0;int mx=0,run=0;for(size_t i=0;i<F.size();i++){if(!i||F[i].first!=F[i-1].first)fr++,fx+=F[i].second,run=0;mx=max(mx,++run);}
    if(k==32&&c>2){FILE*q=fopen(v[2],"w");for(size_t i=0;i<F.size();i++)if(!i||F[i].first!=F[i-1].first){for(int j=0;j<n;j++)if(F[i].first>>j&1)fprintf(q,"%d,%d ",X[j],Y[j]);fputc('\n',q);}fclose(q);}
    rusage r;getrusage(RUSAGE_SELF,&r);
    printf("%d %zu %llu %llu %llu %d %llu %llu %.2f %.0f\n",k,R[k].size(),all,fr,fx,mx,open,mg,now()-t,r.ru_maxrss/1048576.0);fflush(stdout);}
  printf("total %.1f s\n",now()-t0);}
