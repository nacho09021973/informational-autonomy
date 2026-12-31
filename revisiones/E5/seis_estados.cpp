// Auditoria de E5, nacho09021973/informational-autonomy af1a4dd3cf3ad353a27702d813dd90b1f6067c13
// Controladores con m estados totales. Uso: g++ -O3 -o m seis_estados.cpp && ./m 6 0
#include <bits/stdc++.h>
using namespace std;
int W[2][2][4]={{{1,2,3,0},{3,0,1,2}},{{1,2,3,0},{1,3,0,2}}};
int m; int A[8][2],N[8][2]; int dC[8],dK[8];
int y(int x){return x>=2;}
int bestT; long long sols=0,ev=0;
bool check(int w,int*d,int&tm){ // all starts hit, aligned cycles cover
  for(int x0=0;x0<4;x0++)for(int q0=0;q0<m;q0++){int x=x0,q=q0,n=0;
    while(d[q]!=x){int o=y(x),u=A[q][o];x=W[w][u][x];q=N[q][o];if(++n>4*m)return false;}
    tm=max(tm,n);}
  for(int q0=0;q0<m;q0++)if(d[q0]>=0){int x=d[q0],q=q0;for(int i=0;i<m;i++){int o=y(x),u=A[q][o];x=W[w][u][x];q=N[q][o];if(d[q]!=x)return false;}
    int c=0,s=0;for(int i=0;i<m;i++){c|=1<<x;int o=y(x),u=A[q][o];x=W[w][u][x];q=N[q][o];}
    if(c!=15)return false;}
  return true;}
void recK(int i){ if(i==m){ev++;int t=0;if(check(1,dK,t)&&check(0,dC,t)){sols++;if(t<bestT){bestT=t;printf("sol T=%d\n dC",t);for(int j=0;j<m;j++)printf(" %d",dC[j]);printf("\n dK");for(int j=0;j<m;j++)printf(" %d",dK[j]);printf("\n");for(int j=0;j<m;j++)printf(" m%d: o0->(%c,%d) o1->(%c,%d)\n",j,"AB"[A[j][0]],N[j][0],"AB"[A[j][1]],N[j][1]);}}return;}
  int o=1-y(dC[i]);
  for(int u=0;u<2;u++){A[i][o]=u;for(int n=0;n<m;n++)if(dK[i]<0||dK[n]==W[1][u][dK[i]]){N[i][o]=n;recK(i+1);}}}
void decK(int i,int un,int mx){ if(i==m){int c=0;for(int j=0;j<m;j++)if(dK[j]>=0)c|=1<<dK[j];if(c==15)recK(0);return;}
  for(int x=0;x<4;x++)if(y(x)!=y(dC[i])){dK[i]=x;decK(i+1,un,mx);}
  if(un<mx){dK[i]=-1;decK(i+1,un+1,mx);}}
int mx;
void extC(int i){ if(i==m){decK(0,0,mx);return;}
  for(int x=0;x<4;x++){dC[i]=x;for(int u=0;u<2;u++){int o=y(x);A[i][o]=u;for(int n=0;n<i;n++)if(dC[n]==W[0][u][x]){N[i][o]=n;extC(i+1);}}}}
// Con m<6 no cabe el ciclo de seis de C4; con m=8 habria ciclos de ocho que aqui no se enumeran.
int main(int c,char**v){
 if(c!=3||(m=atoi(v[1]))<6||m>7||(mx=atoi(v[2]))<0){fprintf(stderr,"uso: %s m k, con m = 6 o 7 y k >= 0 (estados que pueden no decodificar K4)\n",v[0]);return 2;}
 bestT=99;set<string> seen;int nc=0;
 for(int x0=0;x0<4;x0++)for(int w=0;w<64;w++){int x=x0,cv=0;string s;for(int i=0;i<6;i++){dC[i]=x;cv|=1<<x;int u=w>>i&1;s+=char('0'+2*x+u);A[i][y(x)]=u;N[i][y(x)]=(i+1)%6;x=W[0][u][x];}
  if(x!=x0||cv!=15)continue;bool dup=false;for(int i=0;i<6;i++)dup|=seen.count(s.substr(i)+s.substr(0,i));if(dup)continue;seen.insert(s);nc++;extC(6);}
 printf("m=%d partialK<=%d Ccycles=%d evaluated=%lld solutions=%lld bestT=%d\n",m,mx,nc,ev,sols,bestT);}
