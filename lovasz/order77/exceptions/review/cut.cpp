// least #(triples meeting B and U-B)+#(one point in B, two on the loop) over ALL proper nonempty B of U: min cut from one fixed point to every other one
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;
int main(int c,char**av){string w=av[1];int n;cin>>n;vector<array<int,3>> T(n);for(auto&t:T)cin>>t[0]>>t[1]>>t[2];
 auto cos=[&](int p,int q,V&id){id.assign(n,-1);int k=0;for(int i=0;i<n;i++)if(id[i]<0){V s{i};id[i]=k;while(s.size()){int x=s.back();s.pop_back();for(int g:{p,q})if(id[T[x][g]]<0){id[T[x][g]]=k;s.push_back(T[x][g]);}}k++;}return k;};
 V pt,tr;int v=cos(1,2,pt),m=cos(0,1,tr);vector<set<int>> F(m);for(int i=0;i<n;i++)F[tr[i]].insert(pt[i]);
 vector<char> Z(v+1,0);int x=0;for(char ch:w){Z[pt[x]]=1;x=T[x][ch-'a'];}int nz=count(Z.begin(),Z.end(),1);
 vector<V> H;int one=0,two=0,dg=0;for(auto&f:F){dg+=f.size()!=3;V u;for(int p:f)if(!Z[p])u.push_back(p);int z=f.size()-u.size();one+=z==1;if(z==2&&u.size()==1){two++;u.push_back(v);}if(u.size()>1)H.push_back(u);}
 vector<V> at(v+1);for(int i=0;i<(int)H.size();i++)for(int p:H[i])at[p].push_back(i);
 int s=0;while(Z[s])s++;int best=99,arg=-1;
 // hyperedge flow: from[e],to[e] = points where the unit enters and leaves, -1 if unused
 for(int t=0;t<v;t++)if(!Z[t]&&t!=s){V in(H.size(),-1),out(H.size(),-1);int fl=0;while(fl<12){
   // states: point p =p ; edge-in = N+2e ; edge-out = N+2e+1
   int N=v+1;V pr(N+2*H.size(),-2);deque<int> q{s};pr[s]=-1;while(q.size()&&pr[t]==-2){int y=q.front();q.pop_front();auto go=[&](int z){if(pr[z]==-2){pr[z]=y;q.push_back(z);}};
     if(y<N){for(int e:at[y]){if(in[e]!=y)go(N+2*e);if(out[e]==y)go(N+2*e+1);}}
     else{int e=(y-N)/2;if((y-N)%2==0){if(in[e]<0)go(y+1);else go(in[e]);}else{for(int p:H[e])if(out[e]!=p)go(p);if(in[e]>=0)go(y-1);}}}
   if(pr[t]==-2)break;fl++;V P;for(int y=t;y!=-1;y=pr[y])P.push_back(y);reverse(P.begin(),P.end());V ni=in,no=out;
   // apply as net changes
   map<int,int> usedIn,usedOut;for(size_t i=0;i+1<P.size();i++){int a=P[i],b=P[i+1];if(a<N&&b>=N){int e=(b-N)/2;if((b-N)%2==0){ni[e]=a;usedIn[e]=1;}else if(!usedOut[e])no[e]=-1;}else if(a>=N&&b<N){int e=(a-N)/2;if((a-N)%2==1){no[e]=b;usedOut[e]=1;}else if(!usedIn[e])ni[e]=-1;}}
   in=ni;out=no;}
  if(fl<best)best=fl,arg=t;}
 printf("order %d points %d loop points %d degenerate %d triples one/two points in Z %d %d least cut %d\n",n,v,nz,dg,one,two,best);}
