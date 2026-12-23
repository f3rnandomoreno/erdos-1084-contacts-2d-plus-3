/* Evidence only (not used in any proof): simulated annealing for many contacts among n points of the lattice E8
   (minimal distance scaled to 1), restricted to lattice points at distance <= sqrt2 from the origin.
   usage: anneal n restarts seed        deterministic for a given seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static int V[3000][8], nv; static unsigned long long s;
static double rnd(void){ s^=s<<13; s^=s>>7; s^=s<<17; return (s>>11)/9007199254740992.0; }
static void gen(int *x,int k,int par){              /* doubled coordinates, squared norm <= 16 */
  int n=0,t=0; for(int i=0;i<k;i++){ n+=x[i]*x[i]; t+=x[i]; } if(n>16) return;
  if(k==8){ if(((t%4)+4)%4==0) memcpy(V[nv++],x,8*sizeof(int)); return; }
  for(int v=-4;v<=4;v++) if((v&1)==par){ x[k]=v; gen(x,k+1,par); } }
int main(int c,char **a){
  if(c<4) return 1;
  int n=atoi(a[1]), R=atoi(a[2]), x[8], cur[64], best=0; s=88172645463325252ULL^((unsigned long long)atoi(a[3])*0x9E3779B97F4A7C15ULL);
  gen(x,0,0); gen(x,0,1);
  unsigned char *C=malloc((size_t)nv*nv); int *deg=malloc(nv*sizeof(int)); char *in=malloc(nv);
  for(int p=0;p<nv;p++) for(int q=0;q<nv;q++){ int t=0; for(int i=0;i<8;i++){ int z=V[p][i]-V[q][i]; t+=z*z; } C[(size_t)p*nv+q]=t==8; }
  for(int r=0;r<R;r++){
    memset(in,0,nv); memset(deg,0,nv*sizeof(int)); int e=0;
    for(int i=0;i<n;i++){ int p; do p=rnd()*nv; while(in[p]); cur[i]=p; in[p]=1; e+=deg[p]; for(int q=0;q<nv;q++) deg[q]+=C[(size_t)p*nv+q]; }
    for(double T=2.0;T>0.12;T*=0.99997){
      int i=rnd()*n,p; do p=rnd()*nv; while(in[p]); int o=cur[i], de=deg[p]-C[(size_t)o*nv+p]-deg[o];
      if(de>=0||rnd()<exp(de/T)){ in[o]=0; in[p]=1; cur[i]=p; e+=de; for(int q=0;q<nv;q++) deg[q]+=C[(size_t)p*nv+q]-C[(size_t)o*nv+q]; }
      if(e>best) best=e; } }
  int j=n-16; printf("E8, n=%d: best found %d contacts among %d candidate points; 2d^2+(j-2)d+binom(j,2) = %d for d=8, j=%d\n",n,best,nv,128+(j-2)*8+j*(j-1)/2,j);
  return 0; }
