// Prueba propia de los Lemas 8 y 9 (bloque central y anidamiento) en abstracto.
// Grafo conexo ponderado N>=0 en k<=9 vertices. Solo se conservan los que cumplen la propiedad que da el Lema 4(a) para
// todo subconjunto: si un subconjunto tiene una componente con tau>1, las demas componentes tienen tau<1.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <random>
#include <vector>
#include <map>
using namespace std;
int k;double N[10][10];int adj[10];mt19937_64 rng(1);
double U(){return (rng()>>11)*0x1p-53;}
int comp(int m,int v){int c=1<<v,o=0;while(c!=o){o=c;for(int i=0;i<k;i++)if(c>>i&1)c|=adj[i]&m;}return c;}
double tau(int m){ // potencia sobre N+I
  if(!(m&(m-1)))return 0;double x[10];for(int i=0;i<k;i++)x[i]=(m>>i&1);double l=0;
  for(int it=0;it<3000;it++){double y[10],s=0;for(int i=0;i<k;i++){y[i]=0;if(m>>i&1){y[i]=x[i];for(int j=0;j<k;j++)if(m>>j&1)y[i]+=N[i][j]*x[j];s+=y[i]*y[i];}}
    s=sqrt(s);double e=0;for(int i=0;i<k;i++){y[i]/=s;e+=fabs(y[i]-x[i]);x[i]=y[i];}l=s;if(e<1e-13&&it>3)break;}
  return l-1;}
// bloques (como mascaras) del grafo inducido por m conexo
vector<int> blocks(int m){vector<int> B; // clases de aristas: dos aristas en el mismo bloque sii ningun vertice las separa
  vector<pair<int,int>> E;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if((m>>i&1)&&(m>>j&1)&&(adj[i]>>j&1))E.push_back({i,j});
  vector<int> id(E.size());for(size_t a=0;a<E.size();a++)id[a]=a;
  for(size_t a=0;a<E.size();a++)for(size_t b=0;b<a;b++){bool same=true;for(int v=0;v<k&&same;v++)if(m>>v&1){int r=m&~(1<<v);
      int p=E[a].first==v?E[a].second:E[a].first,q=E[b].first==v?E[b].second:E[b].first;if(!(comp(r,p)>>q&1))same=false;}
    if(same){int x=id[a],y=id[b];for(auto&z:id)if(z==x)z=y;}}
  map<int,int> M;for(size_t a=0;a<E.size();a++)M[id[a]]|=(1<<E[a].first)|(1<<E[a].second);for(auto&p:M)B.push_back(p.second);return B;}
int main(int ac,char**av){double secs=atof(av[1]);clock_t t0=clock();long graphs=0,ok=0,rob=0,pares=0,fuera=0,ctrl=0;long hist[4]={0};
  static double T[512];static int S[512];static bool R[512];static vector<int> CB[512];
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
    k=5+rng()%5;for(int i=0;i<k;i++){adj[i]=0;for(int j=0;j<k;j++)N[i][j]=0;}
    double hi=0.6+1.6*U();auto add=[&](int i,int j){if(i==j||(adj[i]>>j&1))return;double w=0.15+hi*U();if(U()<0.1)w=1;N[i][j]=N[j][i]=w;adj[i]|=1<<j;adj[j]|=1<<i;};
    int mode=rng()%3;for(int i=1;i<k;i++)add(i,mode==0?rng()%i:mode==1?i-1:(int)(rng()%min(i,3)));
    int ex=rng()%(k+1);for(int e=0;e<ex;e++)add(rng()%k,rng()%k);
    graphs++;int F=1<<k;bool good=true;
    for(int m=1;m<F;m++)T[m]=(comp(m,__builtin_ctz(m))==m)?tau(m):-1;
    for(int m=1;m<F&&good;m++){S[m]=0;int r=m,sup=0,ge=0;while(r){int c=comp(m,__builtin_ctz(r));r&=~c;double t=T[c];if(fabs(t-1)<1e-7&&t!=1)t=1;if(t>1){sup++;S[m]=c;}else if(t==1)ge++;}
      if(sup>1||(sup&&ge))good=false;}
    if(!good)continue;S[0]=0;ok++;
    for(int m=1;m<F;m++){R[m]=false;CB[m].clear();if(!S[m])continue;bool r=true;for(int v=0;v<k&&r;v++)if((S[m]>>v&1)&&!S[m&~(1<<v)])r=false;R[m]=r;if(!r)continue;rob++;
      for(int B:blocks(S[m])){bool c=true;for(int v=0;v<k&&c;v++)if(B>>v&1){int q=S[m]&~(1<<v);if(comp(q,__builtin_ctz(q))==q)continue;if((B&~(1<<v))&~S[m&~(1<<v)])c=false;}if(c)CB[m].push_back(B);}
      if(CB[m].empty()){printf("SIN BLOQUE CENTRAL\n");return 1;}
      hist[min((int)CB[m].size(),3)]++;}
    for(int m=1;m<F;m++)if(R[m])for(int B:CB[m])for(int v=0;v<k;v++)if(B>>v&1){int q=m&~(1<<v);if(!R[q])continue;
      for(int B2:CB[q]){pares++;if(B2&~(B&~(1<<v))){fuera++;printf("CONTRAEJEMPLO m=%x B=%x v=%d B2=%x\n",m,B,v,B2);}}
      for(int B2:blocks(S[q]))if(B2&~(B&~(1<<v)))ctrl++;}
  }
  printf("grafos %ld, admisibles %ld, conjuntos robustos %ld, pares (B,B') %ld, violaciones %ld; bloques no centrales fuera de B (control) %ld; numero de bloques centrales 1:%ld 2:%ld >=3:%ld\n",graphs,ok,rob,pares,fuera,ctrl,hist[1],hist[2],hist[3]);}
