// (ab)^3=(bc)^3=1: hexagon graph Y (cosets of <a,b>,<b,c>; edges = b-edges), C = hexagons on (babc)^k. Is there J with (Y/C)-J a tree? By rank.
#include <bits/stdc++.h>
using namespace std;typedef vector<int>P;typedef unsigned long long u;const u M=2147483647ULL;mt19937_64 R;int n;
u pw(u b,u e){u r=1;for(;e;e>>=1,b=b*b%M)if(e&1)r=r*b%M;return r;}
int rnk(vector<vector<u>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u iv=pw(A[r][c],M-2);for(int i=r+1;i<n;i++)if(A[i][c]){u f=M-A[i][c]*iv%M;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%M;}r++;}return r;}
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=x[y[i]];return r;}P one(){P r(n);iota(r.begin(),r.end(),0);return r;}
int ord(const P&p){P e=one(),x=p;int k=1;while(x!=e)x=mul(x,p),k++;return k;}
P inv(int k){P r=one(),s=one();shuffle(s.begin(),s.end(),R);for(int i=0;i<k;i++)swap(r[s[2*i]],r[s[2*i+1]]);return r;}
int main(int c_,char**v_){n=atoi(v_[1]);size_t mx=atoi(v_[2]);double lim=atof(v_[3]);R.seed(atoi(v_[4]));bool sg=atoi(v_[5]);set<vector<int>>seen;auto t0=clock();
 while((clock()-t0)/1e6<lim){int half=sg?n/2:n;int kk=1+R()%(half/2);P a,b,c;
  auto mk=[&](){if(!sg)return inv(kk);int nn=n;n=half;P t=inv(kk);n=nn;P r(n);for(int i=0;i<half;i++)if(t[i]>=i){int f=R()&1,j=t[i];r[i]=j+f*half;r[j+f*half]=i;r[i+half]=j+(1-f)*half;r[j+(1-f)*half]=i+half;}return r;};
  a=mk();b=mk();if(a==b||ord(mul(a,b))!=3)continue;c=mk();if(c==a||c==b||ord(mul(b,c))!=3)continue;
  int l=ord(mul(a,c));if(l<3||(getenv("ODD")&&l%2==0))continue;
  map<P,int>ix{{one(),0}};vector<P>el{one()};vector<array<int,3>>nb;bool big=false;for(size_t i=0;i<el.size()&&!big;i++){array<int,3>z;int s=0;for(const P*g:{&a,&b,&c}){P r=mul(el[i],*g);auto it=ix.emplace(r,el.size());if(it.second)el.push_back(r);z[s++]=it.first->second;}nb.push_back(z);big=el.size()>mx;}if(big)continue;
  int N=el.size();if(N%4||N<=12&&0)continue;vector<int>side(N,-1),Q{0};side[0]=0;bool bip=true;for(size_t i=0;i<Q.size();i++)for(int y:nb[Q[i]])if(side[y]<0)side[y]=1-side[Q[i]],Q.push_back(y);else if(side[y]==side[Q[i]])bip=false;if(!bip)continue;
  int k=ord(mul(mul(a,b),mul(a,c)));if(!seen.insert({N,l,k}).second)continue;
  vector<int>H1(N,-1),H2(N,-1);int h=0;for(int t=0;t<2;t++){auto&H=t?H2:H1;for(int i=0;i<N;i++)if(H[i]<0){int x=i;do{H[x]=h;x=nb[x][1];H[x]=h;x=nb[x][t?2:0];}while(x!=i);h++;}}
  vector<array<int,2>>E;vector<int>eid(N);for(int i=0;i<N;i++)if(i<nb[i][1]){eid[i]=eid[nb[i][1]]=E.size();E.push_back({H1[i],H2[i]});}
  set<int>CE,CV;{int y=0;for(int i=0;i<4*k;i++){int s=i%2==0?1:(i%4==1?0:2);if(s==1){CE.insert(eid[y]);CV.insert(H1[y]);CV.insert(H2[y]);}y=nb[y][s];}if(y)puts("??");}
  int V=h,ne=E.size();vector<int>id(V);int W=1;for(int i=0;i<V;i++)id[i]=CV.count(i)?0:W++;
  vector<vector<array<int,2>>>ad(W),ay(V);int chords=0;vector<array<int,2>>F;for(int e=0;e<ne;e++)if(!CE.count(e)){int x=id[E[e][0]],y=id[E[e][1]];if(!x&&!y)chords++;F.push_back({x,y});}
  int m=F.size();for(int e=0;e<m;e++){ad[F[e][0]].push_back({F[e][1],e});ad[F[e][1]].push_back({F[e][0],e});}
  // spanning tree, cycle basis, functional of each edge
  vector<int>par(W,-2),pe(W,-1),order;vector<char>tr(m,0);par[0]=-1;order.push_back(0);for(size_t i=0;i<order.size();i++)for(auto&z:ad[order[i]])if(par[z[0]]==-2){par[z[0]]=order[i];pe[z[0]]=z[1];tr[z[1]]=1;order.push_back(z[0]);}
  int beta=m-W+1;string res="big";int def=-1;
  if(beta<=900){vector<vector<int>>fn(m,vector<int>(beta,0));int q=0;for(int e=0;e<m;e++)if(!tr[e]){fn[e][q]=1;int x=F[e][1];while(par[x]>=0){fn[pe[x]][q]+=F[pe[x]][0]==x?1:-1;x=par[x];}x=F[e][0];while(par[x]>=0){fn[pe[x]][q]-=F[pe[x]][0]==x?1:-1;x=par[x];}q++;}
   vector<vector<u>>A(beta,vector<u>(beta,0));for(int x=1;x<W;x++){int e=ad[x][0][1],f=ad[x][1][1];u r=R()%M;for(int i=0;i<beta;i++)if(fn[e][i]||fn[f][i])for(int j=0;j<beta;j++){long d=(long)fn[e][i]*fn[f][j]-(long)fn[f][i]*fn[e][j];if(d)A[i][j]=(A[i][j]+r*((d%(long)M+M)%M))%M;}}
   def=beta-rnk(A);res=to_string(def);}
  // build J from the matrix, switch, and walk the cycle through all of G
  string walk="-";if(beta<=130&&def==0){vector<vector<int>>fn(m,vector<int>(beta,0));int q=0;for(int e=0;e<m;e++)if(!tr[e]){fn[e][q]=1;int x=F[e][1];while(par[x]>=0){fn[pe[x]][q]+=F[pe[x]][0]==x?1:-1;x=par[x];}x=F[e][0];while(par[x]>=0){fn[pe[x]][q]-=F[pe[x]][0]==x?1:-1;x=par[x];}q++;}
   vector<u>wt(W);for(auto&x:wt)x=1+R()%(M-1);auto full=[&](){vector<vector<u>>A(beta,vector<u>(beta,0));for(int x=1;x<W;x++)if(wt[x]){int e=ad[x][0][1],f=ad[x][1][1];vector<int>I;for(int i=0;i<beta;i++)if(fn[e][i]||fn[f][i])I.push_back(i);for(int i:I)for(int j:I){long d=(long)fn[e][i]*fn[f][j]-(long)fn[f][i]*fn[e][j];if(d)A[i][j]=(A[i][j]+wt[x]*((d%(long)M+M)%M))%M;}}return rnk(A)==beta;};
   for(int x=1;x<W;x++){u o=wt[x];wt[x]=0;if(!full())wt[x]=o;}int cnt=0;for(int x=1;x<W;x++)cnt+=wt[x]>0;
   // start: all a- and c-edges; toggle W, then the hexagons of J (each loses its a-(c-)edges and gains its b-edges)
   vector<array<char,3>>on(N,{1,0,1});int y=0;for(int i=0;i<4*k;i++){int s=i%2==0?1:(i%4==1?0:2);int z=nb[y][s];if(s==1)on[y][1]=on[z][1]=1;else on[y][s]=on[z][s]=0;y=z;}
   bool ok=cnt==beta/2;for(int g=0;g<N;g++)for(int t=0;t<2;t++){int x=id[(t?H2:H1)[g]];if(x&&wt[x]){on[g][1]=1;on[g][t?2:0]=0;}}
   for(int g=0;g<N;g++)if(on[g][0]+on[g][1]+on[g][2]!=2)ok=false;int len=0;if(ok){int x=0,last=-1;do{int s=0;while(!on[x][s]||s==last)s++;x=nb[x][s];last=s;len++;}while(x&&len<=N);}walk=ok&&len==N?"HAMILTON":"FAIL";}
  int EE=0;{map<P,int>S;P t=mul(mul(b,a),mul(b,c)),x=one();P bab=mul(b,mul(a,b));for(int i=0;i<k;i++){S[x]=1;S[mul(x,bab)]=1;x=mul(x,t);}EE=S.size();if(EE!=2*k||(int)CV.size()!=2*k||(int)CE.size()!=2*k)walk+=" BADLOOP";}
  // components of Y-C and bridges inside
  vector<int>cp(W,-1);map<vector<int>,int>info;vector<int>lo(W),tn(W,-1);int T=0;for(int s=1;s<W;s++)if(cp[s]<0){vector<int>st{s};cp[s]=s;int sites=0,sz=0;while(st.size()){int x=st.back();st.pop_back();sz++;for(auto&z:ad[x])if(!z[0])sites++;else if(cp[z[0]]<0)cp[z[0]]=s,st.push_back(z[0]);}
   int br=0;function<void(int,int)>df=[&](int x,int p){lo[x]=tn[x]=T++;for(auto&z:ad[x])if(z[0]&&z[1]!=p){if(tn[z[0]]<0){df(z[0],z[1]);lo[x]=min(lo[x],lo[z[0]]);if(lo[z[0]]>tn[x])br++;}else lo[x]=min(lo[x],tn[z[0]]);}};df(s,-1);info[{sz,sites,(sz+sites)/2%2,br}]++;}
  printf("%s N=%d l=%d k=%d n=%d C=%d chords=%d beta=%d def=%s comps(size,sites,betaodd,bridges):",walk.c_str(),N,l,k,V,(int)CV.size(),chords,beta,res.c_str());for(auto&t:info)printf(" (%d,%d,%d,%d)x%d",t.first[0],t.first[1],t.first[2],t.first[3],t.second);puts("");}
}
