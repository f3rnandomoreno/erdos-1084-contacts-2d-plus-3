// Recocido propio en reticulos de raices: D_d, E6, E7, E8 (coordenadas dobladas). uso: reticulo TIPO d n segundos semilla formula
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <random>
#include <vector>
#include <ctime>
using namespace std;int main(int c,char**a){char t=a[1][0];int d=atoi(a[2]),n=atoi(a[3]);double secs=atof(a[4]);mt19937_64 g(atoi(a[5]));int f=atoi(a[6]);
  int D=t=='E'?8:d;vector<vector<int>> R; // raices, norma 2 => doblada 8
  if(t=='D'||t=='E'){for(int i=0;i<D;i++)for(int j=i+1;j<D;j++)for(int s=0;s<4;s++){vector<int> v(D,0);v[i]=s&1?2:-2;v[j]=s&2?2:-2;R.push_back(v);}}
  if(t=='E')for(int m=0;m<256;m++)if(__builtin_popcount(m)%2==0){vector<int> v(8);for(int i=0;i<8;i++)v[i]=m>>i&1?-1:1;R.push_back(v);}
  if(t=='A'){D=d+1;for(int i=0;i<D;i++)for(int j=0;j<D;j++)if(i!=j){vector<int> v(D,0);v[i]=2;v[j]=-2;R.push_back(v);}}
  if(t=='E'&&d<8){vector<vector<int>> Q;for(auto&v:R){bool ok=v[6]==v[7];if(d==6)ok=ok&&v[5]==v[6];if(ok)Q.push_back(v);}R=Q;}
  auto U=[&]{return (g()>>11)*0x1p-53;};typedef vector<int> P;int best=0;clock_t t0=clock();long runs=0;vector<P> B;
  auto d2=[&](const P&x,const P&y){int s=0;for(int i=0;i<D;i++)s+=(x[i]-y[i])*(x[i]-y[i]);return s;};
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){vector<P> X(1,P(D,0));runs++;
    auto gen=[&](P&y){y=X[g()%X.size()];auto&r=R[g()%R.size()];for(int i=0;i<D;i++)y[i]+=r[i];};
    while((int)X.size()<n){P y;gen(y);bool q=true;for(auto&x:X)if(x==y)q=false;if(q)X.push_back(y);}
    int e=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)e+=d2(X[i],X[j])==8;
    int L=400000;for(int s=0;s<L;s++){double T=2.0*(1-(double)s/L)+0.15;P y;gen(y);int k=g()%n;int o=0,w=0;bool q=true;for(int j=0;j<n&&q;j++){int z=d2(X[j],y);if(z==0)q=false;if(j!=k){w+=z==8;o+=d2(X[j],X[k])==8;}}
      if(!q)continue;if(w>=o||U()<exp((w-o)/T)){X[k]=y;e+=w-o;if(e>best){best=e;B=X;}}
      if((s&4095)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>secs)break;}}
  printf("%s raices=%zu d=%d n=%d mejor=%d formula=%d recocidos=%ld%s\n",a[1],R.size(),d,n,best,f,runs,best>f?"  <<< MAYOR":"");}
