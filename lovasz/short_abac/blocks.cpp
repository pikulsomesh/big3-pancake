// Exact check (integers, scale 12000) of the block inequalities of SHORT_ABAC.md, section 7. usage: blocks n case(1,2,3; 4 = one case with constant 3, n even; 5 = n=3 without 3- and 4-chains) num den (credit)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; const ll Z=12000; 
int n,cas; ll TH; ll G; // credit per heavy vertex, scaled
const int EX[]={0,0,1,3,4,6,7,9,11,13,16,18,21,24,27,30,33,36,39,42}; // ex(i;C4), case 5
int s2x(int i){return cas==5?(i<=19?2*(3*i-EX[i]):0):i*(2*n+1-i);} // twice s(i)
int Cc(int k){int b=1e9;for(int i=k;i<=max(k,2*k-2);i++)b=min(b,s2x(i));return min((b+1)/2,n*k);}
int cutp(int x,int y){int b=0;for(int k=1;k<=min({x,y,cas==5?6:2*n});k++)b=max(b,Cc(k));for(int z:{x,y})if(z>0&&z<=(cas==5?11:2*n))b=max(b,(s2x(z)+1)/2);return b;}
int cut(int a,int pa,int o,int po){if(a<=0||o<=0)return 0;return max({0,cutp(a,o+1)-pa,cutp(a+1,o)-po});}
struct Ty{int s,p,k,deg;bool light;int qm;ll h,a;bool big;};
ll hmin(int s,int p){if(cas==5)return 0;ll q=2*p*p-2*p+2*s*p; ll A=q*2+s*(s-1)-2*n*(s+p-2),B=4*n-n*s-2*p;return max(0LL,min(A,B))*Z/2;}
Ty mk(int s,int p){Ty t;t.s=s;t.p=p;t.k=s+2*p;t.deg=n*t.k-2*p;t.light=s+p==2&&(2*p<n||cas>=4);t.qm=t.light?(p==2?4:p==1?2:1):0; if(cas==5)t.qm=t.light&&p<2;t.big=2*p>n&&cas<4;ll cap=(4*n-n*s-2*p)*Z/2;
 if(t.big){t.h=max(0LL,cap);t.a=0;return t;}
 ll cr=G*p; if(cas==1&&s==0&&p==2)cr=4*Z; if(cas>=2&&cas<4&&n==5&&s==0&&p==2)cr=3*Z; 
 if(cas==3&&2*p==n-1&&s<=2&&!t.light){t.h=hmin(s,p);t.a=max(0LL,cap-t.h);return t;}
 t.h=t.light?cr:max(cr,hmin(s,p)); if((cas==1||cas>=4)&&!t.light)assert(cr>=hmin(s,p)); t.a=max(0LL,cap-t.h);return t;}
ll partpay(const Ty&t,int q,int T){ if(t.light){ll d=t.h-q*Z;return d<0?n*Z+d:n*Z+d*T/(t.deg-2*q);} if(cas==3&&t.big)return n*Z+T*TH; return n*Z+max(0LL,T*Z/2-t.a);}
int main(int c,char**v){n=atoi(v[1]);cas=atoi(v[2]);int num=atoi(v[3]),den=atoi(v[4]);G=Z*num/den;TH=n<=5?Z*2/5:Z*3/10; // slope for Y2 in case 3
 int M=cas==5?24:3*n;
 // heavy single: G+(nZ-G)/(2n-2) per outside triple  -> scale again by (2n-2)
 int D2=2*n-2; vector<Ty> ty; for(int p=0;p<=n;p++)for(int s=0;s<=2*n+2;s++)if(s+p>=2){ if(cas==1&&2*p>n)continue; if(cas==3&&p>0&&!(s==0&&2*p==n+1)&&!(2*p==n-1&&s<=2&&(n==5||s+p>=3)))continue; ty.push_back(mk(s,p));}
 map<string,pair<int,double>> bad; ll cnt=0; ll minm=1e18;
 auto single=[&](int s1,int pS,int K,int cQ,int cH,int Tsum,int lo1,int lo2,bool div=false)->ll{ // least (scaled by D2) pay of singles
   ll best=4e18; for(int c2=max(lo2*pS,0);c2<=D2*pS;c2++){int c1=max({lo1*s1,K-c2,cQ-(D2*pS-c2)-Tsum,0}); if(c1>n*s1)continue; if(c2<cH-(n*s1-c1)-Tsum)continue; if(div)while((n*s1+D2*pS-c1-c2)%3)c1++; /* |O|=0: triples in B have three vertices in S */ best=min(best,(ll)c1*Z*D2+G*pS*D2+(n*Z-G)*c2);} return best;};
 int pfree=cas==1||cas>=4?n:(cas==2?n-(n+1)/2:0);
 auto rec=[&](string nm,ll pay,ll need,int al,int pS,int r,int pR){ if(pay>=4e17)return; cnt++; if(pay<need){auto&b=bad[nm+" al="+to_string(al)+" pS="+to_string(pS)+" r="+to_string(r)+" pR="+to_string(pR)];b.first++;b.second=max(b.second,(need-pay)/(double)(Z*D2));} else minm=min(minm,pay-need);};
 for(int pS=0;pS<=pfree;pS++)for(int s1=0;s1+2*pS<=M;s1++){int S=s1+pS,al=s1+2*pS;if(S<1)continue;
  int cQ=0,cH=0;
  // |O|=0
  if(S>=3)for(int r=0;r<=M;r++){int pR=n-pS;if(r<2*pR||(al+r)%2==0||al+r<2*n+1)continue; if(r==0)continue;
    cQ=cut(s1,0,r+2*pS,n);cH=cut(2*pS,pS,r+s1,pR);int K=cut(al,pS,r,pR);
    if(r==1)K=max(K,2*n);
    if(r==2)K=max(K,pR==1?2*(2*n-2):2*(2*n-2)+1); 
    if(cas==5&&r<=11)K=max(K,2*(r*n-2*pR)-3*(EX[r]-pR));
    ll p=single(s1,pS,K,cQ,cH,0,max(0,n+1-al),max(0,D2-2*(al-2)),n==4&&al<=2*n); rec("O0",p,(S%2?n:2*n)*Z*D2,al,pS,r,pR);}
  if(S<2)continue;
  for(auto&y:ty){ if(cas==2&&!y.big&&pS+y.p>pfree)continue; if(pS+y.p>n)continue; 
   bool odd=(S+1)%2; if(odd&&!y.light)continue;
   for(int r=0;r<=M;r++){int pR=n-pS-y.p;if(r<2*pR||(al+y.k+r)%2==0||al+y.k+r<2*n+1)continue; 
    
    int kA=cut(al,pS,y.k+r,n-pS),kY=r?cut(al+y.k,pS+y.p,r,pR):0;cQ=cut(s1,0,r+2*pS+y.k,n);cH=cut(2*pS,pS,r+s1+y.k,n-pS);
    ll need=(odd?n:2*n)*Z*D2;
    for(int q=0;q<=y.qm;q++){ll b=4e18;for(int T=0;T<=y.deg-2*q;T++){int K=max(kA-T,kY-(y.deg-q-T)); 
      ll p=single(s1,pS,K,cQ,cH,T,max(0,n+1-al),max(0,D2-2*(al-2)));if(p<4e18)b=min(b,p+partpay(y,q,T)*D2);}
      rec("O1("+to_string(y.s)+","+to_string(y.p)+")q"+to_string(q),b,need,al,pS,r,pR);}}
   // |O|=2, |B| even, y light with possible deficit
   if(y.light&&S%2==0&&y.h<y.qm*Z)for(auto&w:ty){ if(w.light&&w.h<w.qm*Z&&w.p<y.p)continue; if(pS+y.p+w.p>n)continue; if(cas==3&&y.p>0&&y.p==w.p)continue; if(cas==2&&pS+y.p+(w.big?0:w.p)>pfree)continue; 
    for(int r=0;r<=M;r++){int pR=n-pS-y.p-w.p;if(r<2*pR||(al+y.k+w.k+r)%2==0||al+y.k+w.k+r<2*n+1)continue;
     int k=y.k+w.k; int kA=cut(al,pS,k+r,n-pS),k1=cut(al+y.k,pS+y.p,r+w.k,pR+w.p),k2=cut(al+w.k,pS+w.p,r+y.k,pR+y.p),k3=r?cut(al+k,n-pR,r,pR):0;
     cQ=cut(s1,0,r+2*pS+k,n);cH=cut(2*pS,pS,r+s1+k,n-pS);int mk1=min(y.k,w.k);
     double R2=r*n-2*pR-0.5*r*k-1.5*(r*(r-1)/2-pR); // bound (*) for the weight, only used for K
     int K0=max(0,(int)ceil(R2-1e-9));
     for(int q=0;q<=y.qm;q++)for(int q2=0;q2<=w.qm;q2++){ll b=4e18;int d1=y.deg-2*q,d2=w.deg-2*q2;
      for(int T=0;T<=d1;T++)for(int U=0;U<=min(d2,5*n);U++){int K=max({K0,kA-T-U,k1-(d1+q-T)-U,k2-T-(d2+q2-U),k3-(d1+q-T)-(d2+q2-U)});
       ll p=single(s1,pS,K,cQ,cH,T+U,max(0,n+1-al-mk1),max(0,D2-2*(al-2)-2*mk1)); if(p<4e18)b=min(b,p+(partpay(y,q,T)+partpay(w,q2,U))*D2);}
      rec("O2("+to_string(y.s)+","+to_string(y.p)+")("+to_string(w.s)+","+to_string(w.p)+")q"+to_string(q)+to_string(q2),b,2*n*Z*D2,al,pS,r,pR);}}}
  }}
 printf("n=%d case %d credit %d/%d: %lld checks, %zu bad, least margin %.4f\n",n,cas,num,den,cnt,bad.size(),minm/(double)(Z*D2)); int i=0;for(auto&b:bad){if(i++<40)printf("  %s  lack %.3f\n",b.first.c_str(),b.second.second);}
}
