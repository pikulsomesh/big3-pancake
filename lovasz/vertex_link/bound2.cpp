// exact integer check that inequalities (A)-(G) of VERTEX_LINK.md exclude h>=alpha+2.  usage: bound2 mode lo hi ; mode 1 no twins, 2 twin pairs
// prints for each m the largest d such that all (J1,J) with J1<=d' work, J:=d' for every d'<=d  (J = upper bound for nonadjacent non-twin pairs), and check of J=floor(m/5)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 LL;
ll isq(ll n){ll r=sqrtl((long double)n);while(r*r>n)r--;while((r+1)*(r+1)<=n)r++;return r;}
const ll S=100000;
bool solve(int mode,ll m,ll J,ll J1){ ll zs=mode==1?m+4:m+2; ll top=2*m+10; vector<ll> Ls(top+1,0);
 for(ll c=1;c<=top;c++){ ll p=1+J1-J,q=(c-1)*J+((mode==2&&c>1)?m-J:0); ll d=(p*S+isq((p*p+4*q)*S*S)+1)/2+1; d=min(d,(c-1)*S); Ls[c]=(c*(m*S-d)+S-1)/S; }
 vector<ll> best(zs+1,0); for(ll k=1;k<=zs;k++){ ll f=k*m; for(ll i=k;i<=2*k-2;i++)f=min(f,Ls[i]); best[k]=max(best[k-1],f);} 
 vector<ll> suf(top+2,best[zs]); for(ll c=top;c>=1;c--) suf[c]=min(suf[c+1],max(Ls[c],best[min(c,zs)]));
 auto at=[&](ll c){return suf[max(1LL,min(c,top))];};
 for(ll al=0;al<=m;al++) for(ll h=al+2;;h++){
  if(mode==1){ if(2*h*m+3*(m+2)>m*(m+4+al))break; ll c0=max(1LL,m-J-2-al); ll t=2*m-3*J-al-1; ll s=max(c0,t>0?(t+1)/2:1);
   if(at(c0)+(h-1)*at(s)>m*(m+al+2-J1)-10) continue; if(h*m>m*(J1-1)+(al+3)*(J+h)-2) continue; return false; }
  else { if(2*h*m+6*m>m*(m+2+al))break; ll c0=max(1LL,m-J-al); ll t=2*m-3*J+2-al; ll s=max(c0,t>0?(t+1)/2:1);
   if(2*at(c0)+(h-2)*at(s)>m*(m+al-2-J1)) continue; if(h*m>m*(J1-2)+al*(J+h)) continue; return false; } }
 return true; }
int main(int c,char**v){int mode=atoi(v[1]); for(int m=atoi(v[2]);m<=atoi(v[3]);m+=2){ if(m%3==0)continue; int lo=mode==1?2:4; auto allq=[&](int d){for(int j=lo;j<=d;j++)if(!solve(mode,m,d,j))return false;return d>=lo;};
  bool ok5=allq(m/5); if(m<=130){int d=m/5; if(ok5)while(allq(d+1))d++; else while(d>=lo&&!allq(d))d--; int e=1; while(solve(mode,m,e+1,lo))e++; printf("m=%d  common d=%d (%.3f)  J1=%d: J<=%d\n",m,d<lo?0:d,double(d)/m,lo,e);} if(!ok5)printf("m=%d J=floor(m/5) not covered\n",m); fflush(stdout);} puts("done"); }
