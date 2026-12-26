// Test of the accounting inequality (star) and of the table of blocks in EXPANSION.md, on random groups, sets S and partitions.
// Usage: ./acc degree maxorder seconds seed                 sections 3 to 5: m >= 8, n = floor(m/3), c = 1/5, share 0.4
//        ./acc degree maxorder seconds seed mmin mmax n     section 7: this n, c = a/(m-n+a), a = floor(n/2), share s as in constants.py
// Output: "violations" and "violating bounds" must be 0. "types" counts blocks with positive deficit:
// Y0 in Q and j=0; Y0 in Q and j=1; Y0 not in Q and j=0, 1, 2.
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;mt19937_64 R;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
int main(int C,char**V){int dg=atoi(V[1]),cap=atoi(V[2]);double T0=atof(V[3]);R.seed(atoi(V[4]));int mlo=C>5?atoi(V[5]):8,mhi=C>6?atoi(V[6]):1000,nfix=C>7?atoi(V[7]):0;auto t0=chrono::steady_clock::now();set<array<int,3>>seen;
 auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long tests=0,bad=0,pieces=0,pbad=0,groups=0,typ[8]={0},vac=0,multi=0;double minslack=1e9;
 while(el_()<T0){int n=6+rnd(dg-5);P a(n),b,c;iota(a.begin(),a.end(),0);b=c=a;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}
  shuffle(o.begin(),o.end(),R);int qq=1+rnd(n/2);for(int i=0;i<qq;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}
  if(a==b||a==c||b==c)continue;P e(n);iota(e.begin(),e.end(),0);map<P,int>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);}r[k]=it->second;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();auto ord=[&](int x,int y){int g=0,k=0;do{g=nb[nb[g][x]][y];k++;}while(g);return k;};
  if(ord(0,1)!=3)continue;int m=ord(1,2),l=ord(0,2);if(m<mlo||m>mhi||l<4&&nfix)continue;if(!seen.insert({N,m,l}).second)continue;
  vector<int>pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(v>1500||pt[0]==pt[nb[0][0]])continue;vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  set<int>nbh;for(int g=0;g<N;g++)if(pt[g]==0)nbh.insert(pt[nb[g][0]]);if((int)nbh.size()!=2*m)continue;groups++;double cc0=0.2,s0=0.4;if(nfix){int a1=nfix/2;cc0=(double)a1/(m-nfix+a1);s0=-1;for(int i=0;i<=40;i++){double s=i/80.0;bool g=1;for(int k=4;k<200;k++){double q=min(k/2.0,k*(k-1)/(2.0*m));if((1-s)*k-2<(1-2*s+cc0)*q-1e-12)g=0;}if(g)s0=s;}if(s0<0){puts("no share");return 1;}}
  vector<vector<int>>ad(v);for(auto&t:tr)for(int i=0;i<3;i++){ad[t[i]].push_back(t[(i+1)%3]);ad[t[i]].push_back(t[(i+2)%3]);}
  for(int rep=0;rep<400&&el_()<T0;rep++){int nm=nfix?nfix:m/3;vector<char>S(v);vector<int>cc(v);int lim=2+rnd(max(1,v/3)),sz=0;for(int k=0;k<4*lim&&sz<lim;k++){int x=rnd(v);if(S[x])continue;bool g=1;for(int y:ad[x])if(cc[y]>=nm)g=0;if(!g)continue;S[x]=1;sz++;for(int y:ad[x])cc[y]++;}
   // partition: Y0 = S + extras; other parts grown to swallow things; mode controls number of parts of size>=2
   vector<int>part(v,-1);for(int i=0;i<v;i++)if(S[i])part[i]=0;int ex=rnd(3)?rnd(3):rnd(v);int np=1;
   int mode=rnd(5);
   if(mode==0){int w=rnd(v);if(!S[w]){for(int y:ad[w])if(!S[y])part[y]=0;}} // isolate w
   if(mode==1){int w=rnd(v);if(!S[w]){int k=0;for(auto&t:tr)if(t[0]==w||t[1]==w||t[2]==w){vector<int>u;for(int x:t)if(x!=w&&part[x]<0)u.push_back(x);if(u.size()==2)part[u[0]]=part[u[1]]=np++;else if(u.size()==1)part[u[0]]=0;}}}
   if(mode>=2){for(int i=0;i<ex&&i<v;i++){int x=rnd(v);if(part[x]<0)part[x]=0;}}
   if(rnd(2)){// large parts leave a small region free
     vector<int>q{rnd(v)};vector<char>in(v);in[q[0]]=1;int keep=1+rnd(3*m);for(size_t i=0;i<q.size()&&(int)q.size()<keep;i++)for(int y:ad[q[i]])if(!in[y]&&(int)q.size()<keep)in[y]=1,q.push_back(y);
     int g=rnd(3);for(int i=0;i<v;i++)if(!in[i]&&part[i]<0)part[i]=g==0?0:g==1?np:np+rnd(2);np+=2;}
   int t2=rnd(4);if(t2)for(int i=0;i<(t2==1?rnd(4):t2==2?v:v/4);i++){auto&t=tr[rnd(H)];int s=rnd(3);int x=t[s],y=t[(s+1)%3];if(part[x]<0&&part[y]<0){part[x]=part[y]=np;if(rnd(3)==0&&part[t[(s+2)%3]]<0)part[t[(s+2)%3]]=np;np++;}else if(part[x]>0&&part[y]<0&&rnd(3)==0)part[y]=part[x];}
   for(int i=0;i<v;i++)if(part[i]<0)part[i]=np++;{map<int,int>re;re[0]=0;for(int&x:part)x=re.emplace(x,re.size()).first->second;np=re.size();}
   vector<int>sz2(np);for(int x:part)sz2[x]++;
   // blocks: union-find on triples sharing >=2 parts
   vector<set<int>>bl;for(auto&t:tr){int x=part[t[0]],y=part[t[1]],z=part[t[2]];if(x!=y&&y!=z&&x!=z)bl.push_back({x,y,z});}
   if(rnd(2)&&bl.size()>1){int k=rnd(3);while(k--){int i=rnd(bl.size()),j=rnd(bl.size());if(i!=j){bool s=0;for(int x:bl[i])if(bl[j].count(x))s=1;if(s){for(int x:bl[j])bl[i].insert(x);swap(bl[j],bl.back());bl.pop_back();}}if(bl.size()<2)break;}}
   if(bl.size()>400){vector<set<int>>x;} // merge efficiently by pair map
   {bool ch=1;while(ch){ch=0;map<pair<int,int>,int>pm;vector<int>uf(bl.size());iota(uf.begin(),uf.end(),0);function<int(int)>fd=[&](int x){return uf[x]==x?x:uf[x]=fd(uf[x]);};
     vector<vector<int>>at(np);for(size_t i=0;i<bl.size();i++)for(int x:bl[i])at[x].push_back(i);
     for(int x=0;x<np;x++){vector<int>last(np,-1);for(int i:at[x])for(int y:bl[i])if(y>x){if(last[y]>=0&&fd(last[y])!=fd(i)){uf[fd(i)]=fd(last[y]);ch=1;}last[y]=i;}}
     if(ch){map<int,set<int>>g;for(size_t i=0;i<bl.size();i++)g[fd(i)].insert(bl[i].begin(),bl[i].end());bl.clear();for(auto&x:g)bl.push_back(x.second);}}}
   int B=bl.size();double T=v-2*np;for(auto&x:bl)T+=2*(((int)x.size()-1)/2);
   vector<vector<int>>at(np);for(int i=0;i<B;i++)for(int x:bl[i])at[x].push_back(i);
   int e0=sz2[0]-sz;auto isE=[&](int x){return part[x]==0&&!S[x];};
   // designated block per single
   vector<int>des(v,-1);for(int i=0;i<v;i++)if(part[i]&&sz2[part[i]]==1&&at[part[i]].size()){des[i]=at[part[i]][0];for(int b:at[part[i]])if(bl[b].count(0))des[i]=b;}
   // triples -> block
   auto blk=[&](array<int,3>&t){int x=part[t[0]],y=part[t[1]],z=part[t[2]];if(x==y||y==z||x==z)return -1;for(int i:at[x])if(bl[i].count(y))return i;return -2;};
   vector<vector<int>>tq(B);vector<double>Cc(B),E(B),sig(B),eZ(B);vector<int>j(B),Z(B);
   for(int i=0;i<B;i++)for(int x:bl[i])if(x){if(sz2[x]==1)Z[i]++;else j[i]++;}
   vector<map<int,int>>tb(np);vector<int>qY(np),eY(np),tY(np),lY(np);double XE=0;
   for(auto&t:tr){int b=blk(t);if(b==-2){puts("??");return 1;}int in0=0,inE=0;for(int x:t){in0+=part[x]==0;inE+=isE(x);}
     int p0=part[t[0]],p1=part[t[1]],p2=part[t[2]];if(p0==p1&&p1==p2)eY[p0]++;else if(b<0){int two=p0==p1?p0:p1==p2?p1:p0;int one=p0==p1?p2:p1==p2?p0:p1;qY[two]++;lY[one]++;}else for(int x:{p0,p1,p2})tY[x]++,tb[x][b]++;
     for(int x:t)if(part[x]&&sz2[part[x]]==1){for(int Q:at[part[x]])if(Q!=b&&!(in0==2&&des[x]==Q))Cc[Q]++;}
     if(in0==2)for(int x:t)if(part[x]&&des[x]<0)XE+=(inE==1?2:inE==2?4:0);}
   for(int i=0;i<v;i++)if(des[i]>=0)for(int y:ad[i])if(isE(y))E[des[i]]++;
   for(int Q=0;Q<B;Q++){set<int>zz;for(int i=0;i<v;i++)if(part[i]&&sz2[part[i]]==1&&bl[Q].count(part[i]))zz.insert(i);for(int i:zz)for(int y:ad[i]){if(S[y])sig[Q]++;if(!zz.count(y))eZ[Q]++;}}
   double sum=0;for(int Q=0;Q<B;Q++){bool h0=bl[Q].count(0);int par=bl[Q].size()%2==0;double d=(h0?par:1+par)-Cc[Q]/m-j[Q];int kk=0;for(int Y:bl[Q])if(Y&&sz2[Y]>1){if(sz2[Y]==2){if(at[Y][0]==Q)d+=(1+cc0)*qY[Y]/m;kk=2;}else if(sz2[Y]>3)d-=s0*tb[Y][Q]/m;}
     sum+=max(0.0,d-E[Q]/(2*m));if(d-E[Q]/(2*m)>1e-9){pieces++;double k=Z[Q];if(eZ[Q]>sig[Q]+(nfix?max({4.0*m,2*m+2*(1+cc0)+3*k,2*m+(2-2*s0)*min(m/s0,k*(k-1)/2),5+5*k,10+2*k}):max({5.0*m,3*k+2*m+2.4,5*k+4}))+1e-9)pbad++;int ty=h0?(j[Q]?1:0):2+min(j[Q],2);typ[ty]++;if(d>2+1e-9||(d-E[Q]/(2*m)>1+(1+cc0)/m+1e-9&&(j[Q]||h0)))pbad++;}}
   // claim: T >= |Y0|-2 - sum - e0  (|Y0| = lam+e0)
   double slack=T-(sz-2-sum)-(double)lY[0]/m;tests++;minslack=min(minslack,slack);if(slack<-1e-9)bad++;if(sum>0)multi++;
  }}
 printf("groups %ld partitions %ld violations %ld min slack %.4f with positive pieces %ld | pieces %ld violating bounds %ld | types",groups,tests,bad,minslack,multi,pieces,pbad);for(int i=0;i<5;i++)printf(" %ld",typ[i]);puts("");}
