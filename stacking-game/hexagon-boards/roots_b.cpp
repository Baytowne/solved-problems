// ./roots_b HP m n 3 : root sets surviving a max-flow depth test. Shares no code with roots_a.py.
// G[t][j] = most vertices at depth>=j in a ladder tree with t vertices. Split off the subtree of the largest child of the root (v<=t-v by
// the ladder rule): G[t][j]=max_v G[t-v][j]+G[v][j-1], G[t][0]=t, G[1][j>0]=0.  A cell at lattice distance d from its root has depth>=d.
// So cells must be assignable to stacks with #{cells of stack i at distance>=j} <= G[N_i][j] for all j: nested capacities = a flow. Necessary only.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
int G[40][8];int N,k;vector<pair<int,int>>C;int D[200][200];
int dist(int i,int j){int x=C[i].first-C[j].first,y=C[i].second-C[j].second;return (abs(x)+abs(y)+abs(x+y))/2;}
// flow by classes: cells grouped by distance vector; simple augmenting paths over (stack) assignment
int R[4],Z[4];int cntd[4][8];int asg[200];bool seen[200];int bad5[4];
bool fits(int i,int d){for(int j=1;j<=d;j++){}return true;}
bool put(int v){ // Kuhn-style: try to place v, evicting a cell if one nested constraint is tight
  for(int i=0;i<k;i++){int d=D[R[i]][v];if(d>5)continue;
    // tight levels j<=d
    int tight=-1;for(int j=0;j<=d;j++)if(cntd[i][j]>=G[Z[i]][j])tight=j; // deepest tight level
    if(tight<0){asg[v]=i;for(int j=0;j<=d;j++)cntd[i][j]++;return true;}
    if(G[Z[i]][tight]==0)continue;
    // evicting w at distance >= tight relieves every tight level at once
    for(int w=0;w<N;w++)if(asg[w]==i&&!seen[w]&&w!=R[i]&&D[R[i]][w]>=tight){seen[w]=true;int e=D[R[i]][w];
      // temporarily swap: v in, w out, then place w elsewhere
      asg[w]=-1;for(int j=0;j<=e;j++)cntd[i][j]--;asg[v]=i;for(int j=0;j<=d;j++)cntd[i][j]++;
      if(put(w))return true;
      asg[v]=-1;for(int j=0;j<=d;j++)cntd[i][j]--;asg[w]=i;for(int j=0;j<=e;j++)cntd[i][j]++;}}
  return false;}
bool feasible(){memset(cntd,0,sizeof cntd);fill(asg,asg+N,-1);for(int i=0;i<k;i++){asg[R[i]]=i;cntd[i][0]=1;}
  // hardest cells first
  static int ord[200];int m=0;for(int v=0;v<N;v++)if(asg[v]<0)ord[m++]=v;auto md=[&](int v){int d=99;for(int i=0;i<k;i++)d=min(d,D[R[i]][v]);return d;};
  sort(ord,ord+m,[&](int a,int b){int x=md(a),y=md(b);return x!=y?x>y:a<b;});
  for(int a=0;a<m;a++){if(asg[ord[a]]>=0)continue;fill(seen,seen+N,false);seen[ord[a]]=true;if(!put(ord[a]))return false;}return true;}
// explicit witness of infeasibility: radii d_i in {-1..5} with sum of (N_i - G[N_i][d_i+1]) > |union of balls of radius d_i|  (d=-1: stack ignored)
bool cut(){int d[4]={-1,-1,-1,-1};while(1){int need=0,u=0;for(int i=0;i<k;i++)if(d[i]>=0)need+=Z[i]-G[Z[i]][d[i]+1];
  for(int v=0;v<N;v++)for(int i=0;i<k;i++)if(D[R[i]][v]<=d[i]){u++;break;}if(need>u)return true;
  int i=0;while(i<k&&d[i]==5)d[i++]=-1;if(i==k)return false;d[i]++;}}
long mism=0;
int main(int c,char**a){string K=a[1];int p=atoi(a[2]),q=atoi(a[3]);k=atoi(a[4]);
 if(K=="HP"){for(int i=0;i<p;i++)for(int j=0;j<q;j++)C.push_back({i,j});}
 else for(int i=1-p;i<p;i++)for(int j=1-p;j<p;j++)if((abs(i)+abs(j)+abs(i+j))/2<p)C.push_back({i,j});
 N=C.size();for(int i=0;i<N;i++)for(int j=0;j<N;j++)D[i][j]=dist(i,j);
 for(int t=1;t<=32;t++){G[t][0]=t;for(int j=1;j<8;j++){G[t][j]=0;for(int v=1;v<=t-v;v++)G[t][j]=max(G[t][j],G[t-v][j]+G[v][j-1]);}}
 long sets=0,tests=0,ss=0,surv=0;vector<int>r(k);for(int i=0;i<k;i++)r[i]=i;
 while(1){sets++;for(int i=0;i<k;i++)R[i]=r[i];bool any=false,cov=true;
   for(int v=0;v<N&&cov;v++){bool ok=false;for(int i=0;i<k;i++)ok|=D[R[i]][v]<=5;cov=ok;}
   if(cov){string s;int z[4];auto rec=[&](auto&self,int i,int left)->void{if(i==k-1){if(left<1||left>32)return;Z[i]=left;tests++;bool fe=feasible();if(fe==cut())mism++;if(fe){any=true;ss++;for(int x=0;x<k;x++)s+=(x?",":" ")+to_string(Z[x]);}return;}
     for(int x=1;x<=32;x++){if(left-x<k-1-i||left-x>32*(k-1-i))continue;Z[i]=x;self(self,i+1,left-x);}};rec(rec,0,N);
     if(any){surv++;for(int x:r)printf("%d ",x);printf("|%s\n",s.c_str());}}
   int i=k-1;while(i>=0&&r[i]==N-k+i)i--;if(i<0)break;r[i]++;for(int j=i+1;j<k;j++)r[j]=r[j-1]+1;}
 fprintf(stderr,"%s %d %d k%d cells %d: root sets %ld, size tests %ld, surviving (roots,sizes) %ld, surviving root sets %ld, rejections without a counting witness %ld\n",K.c_str(),p,q,k,N,sets,tests,ss,surv,mism);}
