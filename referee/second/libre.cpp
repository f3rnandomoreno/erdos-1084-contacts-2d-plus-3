// Busqueda libre (sin reticulo): recocido; mover = quitar r puntos y reponer en intersecciones de d esferas unidad.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <random>
#include <vector>
#include <algorithm>
#include <ctime>
using namespace std;
const int MD=12,MN=30; typedef double V[MD];
int d,n; mt19937_64 rng; const double T1=1e-7;
double U(){return (rng()>>11)*0x1p-53;}
int R(int k){return rng()%k;}
double d2(const double*a,const double*b){double s=0;for(int k=0;k<d;k++){double t=a[k]-b[k];s+=t*t;}return s;}
// contactos de x con P[0..m); -1 si inadmisible
int cont(const double*x,double P[][MD],int m){int c=0;for(int i=0;i<m;i++){double e=d2(x,P[i])-1;if(e<-T1)return -1;if(e<T1)c++;}return c;}
// intersecta esferas unidad en d puntos elegidos; hasta 2 soluciones
int inter(double P[][MD],int*id,double out[2][MD]){
  double A[MD][MD+2];
  // 2(p_i-p_0).x = |p_i|^2-|p_0|^2 ; y=x-p0 : 2(p_i-p0).y=|p_i-p0|^2 ; d-1 ecuaciones, solucion y=u+t v
  int m=d-1;
  for(int i=0;i<m;i++){double s=0;for(int k=0;k<d;k++){double t=P[id[i+1]][k]-P[id[0]][k];A[i][k]=2*t;s+=t*t;}A[i][d]=s;}
  int piv[MD];bool used[MD]={0};
  for(int i=0;i<m;i++){int br=-1,bc=-1;double b=1e-6;for(int r=i;r<m;r++)for(int k=0;k<d;k++)if(!used[k]&&fabs(A[r][k])>b){b=fabs(A[r][k]);br=r;bc=k;}
    if(br<0)return 0; if(br!=i)for(int k=0;k<=d;k++)swap(A[br][k],A[i][k]);
    piv[i]=bc;used[bc]=1;double q=1/A[i][bc];for(int k=0;k<=d;k++)A[i][k]*=q;
    for(int r=0;r<m;r++)if(r!=i){double f=A[r][bc];if(f!=0)for(int k=0;k<=d;k++)A[r][k]-=f*A[i][k];}}
  int fr=0;while(used[fr])fr++;
  double u[MD]={0},v[MD]={0};v[fr]=1;for(int i=0;i<m;i++){u[piv[i]]=A[i][d];v[piv[i]]=-A[i][fr];}
  double a=0,b=0,c=-1;for(int k=0;k<d;k++){a+=v[k]*v[k];b+=u[k]*v[k];c+=u[k]*u[k];}
  double D=b*b-a*c;if(D<-1e-10)return 0;if(D<0)D=0;D=sqrt(D);
  for(int s=0;s<2;s++){double t=(-b+(s?D:-D))/a;for(int k=0;k<d;k++)out[s][k]=P[id[0]][k]+u[k]+t*v[k];}
  return 2;}
int total(double P[][MD],int m){int c=0;for(int i=1;i<m;i++){int q=cont(P[i],P,i);if(q<0)return -1;c+=q;}return c;}
void start(double P[][MD]){ // simplex creciente aleatorio: empieza con d+1 puntos equidistantes por intersecciones
  // simplex: e_k/sqrt2 en R^{d+1} no cabe; construir recursivo
  memset(P,0,sizeof(double)*MD*MN);
  for(int i=1;i<=d;i++){ // coordenadas de simplex de arista 1
    for(int k=0;k<i-1;k++){double s=0;for(int j=1;j<=0;j++);P[i][k]=0;}
    // P[i][k]: centroide de los anteriores + altura
    for(int k=0;k<i;k++){double s=0;for(int j=0;j<i;j++)s+=P[j][k];P[i][k]=s/i;}
    double r=0;for(int k=0;k<i;k++){r+=(P[0][k]-P[i][k])*(P[0][k]-P[i][k]);}
    P[i][i-1]=sqrt(1-r);
  }}
int semilla(double P[][MD],int k){ // k=0: simplex; k>=1: k pares opuestos + d-k vertices (d+k puntos)
  if(k==0){start(P);return d+1;}
  memset(P,0,sizeof(double)*MD*MN);double a=sqrt(0.5);int m=0;
  for(int i=0;i<d;i++){P[m++][i]=a;if(i<k)P[m++][i]=-a;}return m;}
int addbest(double P[][MD],int m,int tries,double temp){ // anade un punto; devuelve contactos o -1
  int id[MN];double out[2][MD],best[MD];int bc=-1;double bs=-1;
  for(int t=0;t<tries;t++){
    for(int i=0;i<m;i++)id[i]=i;for(int i=0;i<d;i++)swap(id[i],id[i+R(m-i)]);
    int q=inter(P,id,out);for(int s=0;s<q;s++){int c=cont(out[s],P,m);if(c<d)continue;double sc=c+temp*(-log(-log(U()+1e-300)+1e-300));if(bc<0||sc>bs){bs=sc;bc=c;memcpy(best,out[s],sizeof best);}}}
  if(bc>=0)memcpy(P[m],best,sizeof best);return bc;}
int main(int ac,char**av){
  d=atoi(av[1]);n=atoi(av[2]);double secs=atof(av[3]);rng.seed(atoi(av[4]));int target=ac>5?atoi(av[5]):0;
  static double P[MN][MD],Q[MN][MD],B[MN][MD];int best=0;long it=0,rest=0;clock_t t0=clock();vector<int> hist(1000,0),porK(MD+1,0);
  while((double)(clock()-t0)/CLOCKS_PER_SEC<secs){
    int kk=R(d+1);int m=semilla(P,kk);rest++;if(m>n)continue;bool ok=true;while(m<n){if(addbest(P,m,60,1.0)<0){ok=false;break;}m++;}
    if(!ok)continue;int cur=total(P,n);if(cur<0)continue;int lb=cur;
    int L=4000;for(int s=0;s<L;s++,it++){double T=1.2*(1-(double)s/L)+0.15;
      memcpy(Q,P,sizeof P);int r=1+R(U()<0.3?5:3);if(r>n-d-1)r=n-d-1;int mm=n;
      for(int k=0;k<r;k++){ // quita preferentemente los de pocos contactos
        int bi=R(mm),bcn=cont(Q[bi],Q,mm);for(int z=0;z<1;z++){int j=R(mm);int c=cont(Q[j],Q,mm);if(c<bcn){bcn=c;bi=j;}}
        mm--;if(bi!=mm){double tmp[MD];memcpy(tmp,Q[bi],sizeof tmp);memcpy(Q[bi],Q[mm],sizeof tmp);memcpy(Q[mm],tmp,sizeof tmp);}}
      bool g=true;while(mm<n){if(addbest(Q,mm,40,0.6)<0){g=false;break;}mm++;}
      if(!g)continue;int c=total(Q,n);if(c<0)continue;
      if(c>=cur||U()<exp((c-cur)/T)){memcpy(P,Q,sizeof P);cur=c;}
      if(cur>lb)lb=cur;
      if(cur>best){best=cur;memcpy(B,P,sizeof P);printf("d=%d n=%d best=%d t=%.0f\n",d,n,best,(double)(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);}
      if((s&255)==0&&(double)(clock()-t0)/CLOCKS_PER_SEC>secs)break;}
    hist[lb]++;if(lb>porK[kk])porK[kk]=lb;}
  printf("FIN d=%d n=%d best=%d objetivo=%d reinicios=%ld it=%ld |",d,n,best,target,rest,it);for(int i=best;i>best-5&&i>=0;i--)printf(" %d:%d",i,hist[i]);printf(" | mejor por semilla k:");for(int k=0;k<=d;k++)printf(" %d",porK[k]);printf("\n");
  if(target&&best>target){printf("MEJOR QUE LA FORMULA\n");for(int i=0;i<n;i++){for(int k=0;k<d;k++)printf("%.12f ",B[i][k]);printf("\n");}}
}
