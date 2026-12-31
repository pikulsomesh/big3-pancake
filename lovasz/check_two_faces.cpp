// Family 3 of SHORT_RELATIONS.md: leaves out the edges of TWO_FACES.md, counts the cycles, tests the tree by a rank.
// Usage: ./check_two_faces maxOrder seconds seed maxDegree maxPoints, e.g. 40000 55 1 60 900
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; mt19937_64 rng;
P mul(const P&x,const P&y){P r(x.size());for(size_t i=0;i<x.size();i++)r[i]=y[x[i]];return r;}
const uint64_t Q=2147483647ULL;
uint64_t pw(uint64_t a,uint64_t e){uint64_t r=1;for(;e;e>>=1,a=a*a%Q)if(e&1)r=r*a%Q;return r;}
int rankm(vector<vector<uint32_t>>&M){int n=M.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=-1;for(int i=r;i<n;i++)if(M[i][c]){p=i;break;}if(p<0)continue;swap(M[p],M[r]);uint64_t iv=pw(M[r][c],Q-2);for(int j=c;j<n;j++)M[r][j]=M[r][j]*iv%Q;for(int i=r+1;i<n;i++)if(M[i][c]){uint64_t f=Q-M[i][c];for(int j=c;j<n;j++)M[i][j]=(M[i][j]+f*M[r][j])%Q;}r++;}return r;}
int main(int argc,char**argv){size_t maxOrder=atoi(argv[1]);double secs=atof(argv[2]);rng.seed(atoi(argv[3]));int nmax=atoi(argv[4]);int vmax=atoi(argv[5]);
 auto t0=chrono::steady_clock::now();auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};set<array<int,4>>seen;
 while(el_()<secs){int n=9+rng()%(nmax-8);P id(n),u,c,t;iota(id.begin(),id.end(),0);u=c=t=id;vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);int i=0;
 while(i<n){int k=rng()%6;int*q=&p[i];if(k==0)i++;else if(k==1&&i+2<=n){c[q[0]]=q[1];c[q[1]]=q[0];i+=2;}else if(k==2&&i+3<=n){for(int j=0;j<3;j++)u[q[j]]=q[(j+1)%3];if(rng()%2){c[q[0]]=q[1];c[q[1]]=q[0];}i+=3;}
 else if((k==3||k==4)&&i+6<=n){int z=rng()%3;for(int j=0;j<3;j++){u[q[j]]=q[(j+1)%3];if(z)u[q[3+j]]=q[3+(j+z)%3];c[q[j]]=q[3+j];c[q[3+j]]=q[j];}i+=6;}
 else if(k==5&&i+9<=n){for(int x=0;x<3;x++)for(int y=0;y<3;y++){u[q[3*x+y]]=q[3*((x+1)%3)+y];c[q[3*x+y]]=q[3*y+x];}i+=9;}}
 vector<array<int,3>>cyc;vector<int>fix;for(int x=0;x<n;x++){if(u[x]==x)fix.push_back(x);else if(x<u[x]&&x<u[u[x]])cyc.push_back({x,u[x],u[u[x]]});}
 shuffle(cyc.begin(),cyc.end(),rng);shuffle(fix.begin(),fix.end(),rng);
 for(size_t j=0;j<cyc.size();){int r=rng()%3;if(j+1<cyc.size()&&rng()%4){for(int e=0;e<3;e++){int x=cyc[j][e],y=cyc[j+1][(r+3-e)%3];t[x]=y;t[y]=x;}j+=2;}else{for(int e=0;e<3;e++)t[cyc[j][e]]=cyc[j][(r+3-e)%3];j++;}}
 for(size_t j=0;j+1<fix.size();j+=2)if(rng()%4){t[fix[j]]=fix[j+1];t[fix[j+1]]=fix[j];}
 P v=mul(mul(c,u),c);if(u==id||c==id||t==id||mul(u,v)!=mul(v,u)||mul(mul(t,u),t)!=mul(u,u))continue;
 P a=mul(t,u),b=mul(a,u);if(mul(a,b)!=u||mul(a,a)!=id||mul(b,b)!=id||a==c||b==c)continue;
 P*g[3]={&a,&b,&c};unordered_map<string,int>ix;auto K=[](const P&x){return string(x.begin(),x.end());};vector<P>el{id};ix[K(id)]=0;vector<array<int,3>>nb;bool big=false;
 // quick order bounds
 for(size_t h=0;h<el.size()&&!big;h++){array<int,3>r;for(int s=0;s<3;s++){P y=mul(el[h],*g[s]);auto it=ix.emplace(K(y),el.size());if(it.second)el.push_back(y);r[s]=it.first->second;}nb.push_back(r);big=el.size()>maxOrder;}
 if(big)continue;int N=el.size();
 auto ord=[&](int s,int s2){int x=0,k=0;do{x=nb[nb[x][s]][s2];k++;}while(x);return k;};
 vector<int>col(N,-1);col[0]=0;bool bip=true;for(int h=0;h<N;h++)for(int s=0;s<3;s++){int y=nb[h][s];if(col[y]<0)col[y]=1-col[h];else if(col[y]==col[h])bip=false;}if(!bip)continue;
 for(int sw=0;sw<2;sw++){if(sw)for(auto&r:nb)swap(r[0],r[1]);
 int m=ord(1,2),l=ord(0,2);array<int,4>key{N,m,l,0};{int x=0;do{for(int s:{0,1,0,2})x=nb[x][s];key[3]++;}while(x);}
 if(!seen.insert(key).second)continue;int V=N/(2*m);if(V%2||V>vmax||m<5)continue;
 vector<int>pt(N,-1);int np=0;for(int x=0;x<N;x++)if(pt[x]<0){int y=x;do{pt[y]=np;y=nb[y][1];pt[y]=np;y=nb[y][2];}while(y!=x);np++;}
 // overlap: D cap aDa = stabilizer of point aD in D
 int kk=0;{int y=0;for(int i=0;i<m;i++){int z=y;/* y in D: is y a D == aD */ if(pt[nb[z][0]]==pt[nb[0][0]])kk++;z=nb[y][1];if(pt[nb[z][0]]==pt[nb[0][0]])kk++;y=nb[nb[y][1]][2];}}
 // J
 vector<set<int>>nbr(np);vector<int>hx(N,-1);vector<array<int,3>>H;for(int x=0;x<N;x++)if(!col[x]&&hx[x]<0){int y=x,k=H.size();array<int,3>T;for(int i=0;i<3;i++){hx[y]=k;T[i]=pt[y];y=nb[y][0];hx[y]=k;y=nb[y][1];}H.push_back(T);for(int i:T)for(int j:T)if(i!=j)nbr[i].insert(j);}
 int J=0;for(int q=0;q<np;q++)if(q!=pt[0]){int s=0;for(int z:nbr[pt[0]])s+=nbr[q].count(z);J=max(J,s);}
 // is there a 3-chain (edge pt0-x with common neighbours not on common hexagon)
 // toggle: O = omitted c-edges. grid points: base even x0=1; piece x u^i v^j, c-edge at x_ij joins h_i.. 
 auto U=[&](int x){return nb[nb[x][0]][1];};auto VV=[&](int x){return nb[U(nb[x][2])][2];};
 // points p(i,j)=point of x=u^i v^j ; explode p(0,1),p(1,0): omit all c edges there but the grid one; at p(0,0),p(1,1) omit only the grid c-edge
 string res;for(int mode=2;mode<3;mode++){vector<char>om(N,0);int e00=0,e10=U(0),e01=VV(0),e11=VV(U(0));
 if(mode==0){for(int x:{e10,e01}){int y=x;for(int i=0;i<m;i++){om[y]=om[nb[y][2]]=1;y=nb[nb[y][1]][2];}}
 for(int x:{e10,e01})om[x]=om[nb[x][2]]=0;for(int x:{e00,e11})om[x]=om[nb[x][2]]=1;}
 else if(mode==2){vector<int>cnt(N,0);for(int x:{e10,e01}){int y=x;for(int i=0;i<l;i++){cnt[y]++;cnt[nb[y][2]]++;y=nb[nb[y][2]][0];}}
 for(int x:{e10,e01,e00,e11}){cnt[x]+=(x==e10||x==e01)?-1:1;cnt[nb[x][2]]+=(x==e10||x==e01)?-1:1;}
 bool dup=false;set<int>Z;int tot=0;for(int x=0;x<N;x++){if(cnt[x]!=0&&cnt[x]!=1)dup=true;om[x]=cnt[x]&1;if(om[x]&&!col[x]){Z.insert(pt[x]);tot++;}}
 int pp=0;for(int x:Z)for(int y:Z)if(x<y&&nbr[x].count(y))pp++;
 res+=" Z="+to_string(Z.size())+(dup||(int)Z.size()<2*l?"(rep)":"")+" p="+to_string(pp)+" want "+to_string(V-2*l+1);}
 else{int y=0;for(int i=0;i<m;i++){om[y]=om[nb[y][2]]=1;y=nb[nb[y][1]][2];}}
 vector<int>out(N);vector<char>touch(H.size(),0);bool bad=false;for(int x=0;x<N;x++)if(om[x])touch[hx[x]]=1;
 for(int x=0;x<N;x++){if(om[x]){out[x]=2;continue;}if(!touch[hx[x]]){out[x]=0;continue;}int y=x,k=0,s=0;while(!om[y]){y=nb[y][s];s=1-s;k++;}out[x]=k%2?1:0;}
 for(int x=0;x<N;x++)if(out[nb[x][out[x]]]!=out[x])bad=true;
 if(bad){res+=" [not2f]";continue;}
 vector<int>cy(N,-1);int nc=0;for(int x=0;x<N;x++)if(cy[x]<0){int y=x,last=-1;do{cy[y]=nc;int s=0;while(s==out[y]||s==last)s++;y=nb[y][s];last=s;}while(y!=x);nc++;}
 vector<vector<uint32_t>>M(nc,vector<uint32_t>(nc,0));for(int x=0;x<N;x++)if(!col[x]&&!touch[hx[x]]){int y=nb[nb[x][0]][1],z=nb[nb[y][0]][1];if(x>y||x>z)continue;int A=cy[x],B=cy[y],C=cy[z];if(A==B||B==C||A==C)continue;uint64_t w=1+rng()%(Q-1);auto ad=[&](int i,int j){M[i][j]=(M[i][j]+w)%Q;M[j][i]=(M[j][i]+Q-w)%Q;};ad(A,B);ad(B,C);ad(C,A);}
 M.pop_back();for(auto&r:M)r.pop_back();int rk=rankm(M);res+=string(" | two faces: ")+to_string(nc)+" cycles rank "+to_string(rk)+(rk==nc-1?" TREE":" no");}
 printf("|G|=%d m=%d l=%d v=%d K=%d J=%d |abac|=%d deg %d:%s\n",N,m,l,V,kk,J,key[3],n,res.c_str());fflush(stdout);}}
}
