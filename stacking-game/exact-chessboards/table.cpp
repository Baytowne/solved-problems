// Fewest stacks reachable on a by b chessboards, a, b <= 560, by cutting them into the boards in boards.txt.
// Cuts: one straight cut, or a pinwheel (four boards around one from the list). See PROOF.md.
#include <algorithm>
#include <array>
#include <cstdio>
#include <fstream>
#include <map>
#include <set>
#include <vector>
using namespace std;
const int N=560;static int f[N+1][N+1];int c(int a,int b){return (a*b+65)/66;}
int main(){ifstream in("boards.txt");vector<array<int,3>>B;int p,q,k;for(auto&r:f)fill(r,r+N+1,1<<20);for(int i=0;i<=N;i++)f[i][0]=f[0][i]=0;
 map<pair<int,int>,int>L;while(in>>p>>q>>k){L[{p,q}]=k;L[{q,p}]=k;}
 for(auto&e:L)if(e.second==c(e.first.first,e.first.second)&&e.first.first>=7)B.push_back({e.first.first,e.first.second,e.second});
 long pin=0,ok=0;
 for(int a=1;a<=N;a++)for(int b=1;b<=a;b++){int v=1<<20,w=c(a,b);auto it=L.find({a,b});if(it!=L.end())v=it->second;
  for(int i=1;i<=a/2;i++)v=min(v,f[i][b]+f[a-i][b]);for(int i=1;i<=b/2;i++)v=min(v,f[a][i]+f[a][b-i]);
  if(v>w&&66*w-a*b<=8&&b>=60){pin++;for(auto&t:B){int A=t[0],Q=t[1];if(A>a||Q>b)continue;
    for(int x=0;x<=a-A&&v>w;x++)for(int y=0;y<=b-Q;y++){int u=a-A-x,r=b-Q-y;int z=t[2]+f[x][y+Q]+f[x+A][r]+f[u][Q+r]+f[A+u][y];if(z<v)v=z;}}ok+=v<=w;}
  f[a][b]=f[b][a]=v;}
 int s=0,m0=0;for(int a=1;a<=N;a++)if(f[a][264]!=4*a)s=a;long bad=0;
 for(int a=1;a<=N;a++)for(int b=a;b<=N;b++)if(f[a][b]>c(a,b)){m0=max(m0,a);if(a>=200)bad++;}
 int n=m0+1;bool full=n+263<=N&&s<n;
 printf("a by 264 splits into stacks of 66 for every a from %d to %d\n",s+1,N);
 printf("largest smaller side that misses the limit: %d\n",m0);
 printf(full?"PASS: ceil(ab/66) stacks for all a, b >= %d\n":"table too small (%d)\n",n);}
