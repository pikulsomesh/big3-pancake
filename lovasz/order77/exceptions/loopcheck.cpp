// loopcheck.cpp: ./loopcheck letters mode < in (name|relators)   letters: x1..xr of a closed walk a x1 a x2 ... a xr
// For each group (mode q: and all its quotients with |ac|=|bc|=7, bipartite): the walk, its points Z, the conditions of the loop theorem, and
// the least f'(B) = #(triples meeting B and U-B) + #(triples with one point in B and two in Z), over all B with 0 < B < U, by maximum flow.
// If the conditions fail: is there a forest of (v-|Z|)/2 triples after Z is contracted? (random alternating matrix, rank modulo a prime)
#include "grp.h"
typedef unsigned long long u64;const u64 PR=2305843009213693951ULL;static u64 mul(u64 a,u64 b){return (unsigned __int128)a*b%PR;}static u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
int l=7,m=7;string S;bool allq;map<Tab,string> done_;
static bool ok(const Tab&t){if(ord(t,"ac")!=l||ord(t,"bc")!=m||ord(t,"ab")!=3)return false;vector<int> p(t.size(),-1);p[0]=0;for(size_t x=0;x<t.size();x++)for(int y:t[x]){if(p[y]<0)p[y]=1-p[x];else if(p[y]==p[x])return false;}return true;}
static void check(const Tab&t,const string&nm){vector<int> pt,tr;int V=cosets(t,1,2,pt),C=cosets(t,0,1,tr);printf("%s | order %zu v %d k %d",nm.c_str(),t.size(),V,ord(t,"abac"));if(V%2){puts(" v odd");return;}
  set<int> D;string bc;for(int i=0;i<m;i++)for(string b:{"","b"})D.insert(go(t,rep("bc",i)+b));int ov=0;for(int i=0;i<m;i++)for(string b:{"","b"})ov+=D.count(go(t,"a"+rep("bc",i)+b+"a"));printf(" |D^aDa| %d",ov);
  vector<char> Z(V,0);int x=0,nz=0;for(char c:S){x=t[x][0];if(!Z[pt[x]]){Z[pt[x]]=1;nz++;}x=t[x][c-'a'];}bool good=x==0&&nz==(int)S.size();printf(" closed %d points %d/%zu",x==0,nz,S.size());if(!good){puts(" NOT USABLE");return;}
  vector<vector<int>> E(C),F;for(size_t g=0;g<t.size();g++){auto&e=E[tr[g]];if(find(e.begin(),e.end(),pt[g])==e.end())e.push_back(pt[g]);}
  int two=0,one=0,dg=0;for(auto&e:E){vector<int> f;for(int y:e)if(!Z[y])f.push_back(y);dg+=e.size()!=3;int z=e.size()-f.size();one+=z==1;if(z==2){two++;f.push_back(V);}if(f.size()>1)F.push_back(f);}
  Flow fl(V+1,F);int mn=99;for(auto&f:F)for(size_t j=1;j<f.size();j++)if(f[0]<V&&f[j]<V)mn=min(mn,fl.run(f[0],f[j],m+1));
  printf(" two %d one %d degenerate %d min f' %d",two,one,dg,mn);
  if(dg||3*two>=5*m||mn<m){int n=V-nz;if(n>3500){puts(" CONDITIONS FAIL, not tested");return;}   // forest test
    vector<int> id(V,-1);int k=0;for(int i=0;i<V;i++)if(!Z[i])id[i]=k++;mt19937_64 rg(5);vector<vector<u64>> A(n,vector<u64>(n,0));
    for(auto&e:E){if(e.size()!=3)continue;int z=0;for(int y:e)z+=Z[y];if(z>1)continue;u64 w=rg()%PR;auto add=[&](int a,int b,u64 c){if(id[a]<0||id[b]<0)return;a=id[a];b=id[b];A[a][b]=(A[a][b]+c)%PR;A[b][a]=(A[b][a]+PR-c)%PR;};   // w (x1-x0)^(x2-x0)
      add(e[1],e[2],w);add(e[2],e[0],w);add(e[0],e[1],w);}
    int r=0;for(int c=0;c<n;c++){int p=-1;for(int i=r;i<n;i++)if(A[i][c]){p=i;break;}if(p<0)continue;swap(A[p],A[r]);u64 iv=pw(A[r][c],PR-2);for(int i=r+1;i<n;i++)if(A[i][c]){u64 f=mul(A[i][c],iv);for(int j=c;j<n;j++)A[i][j]=(A[i][j]+PR-mul(f,A[r][j]))%PR;}r++;}
    printf(" forest %s (rank %d of %d)",r==n?"exists":"NOT FOUND",r,n);}else printf(" OK");puts("");fflush(stdout);}
static void rec(const Tab&t,const string&nm){if(!ok(t)||done_.count(t))return;done_[t]=nm;check(t,nm);if(!allq)return;
  int N=t.size();vector<int> up(N,-1);vector<char> lt(N);for(int x=0;x<N;x++)for(int g=0;g<3;g++){int y=t[x][g];if(y&&up[y]<0){up[y]=x;lt[y]=g;}}auto word=[&](int x){string w;while(x){w+=char('a'+lt[x]);x=up[x];}reverse(w.begin(),w.end());return w;};
  vector<char> dn(N,0);dn[0]=1;for(int x=1;x<N;x++){if(dn[x])continue;vector<int> c={x};dn[x]=1;for(size_t i=0;i<c.size();i++){string w=word(c[i]);for(int g=0;g<3;g++){int z=t[go(t,w,t[0][g])][g];if(!dn[z]){dn[z]=1;c.push_back(z);}}}
    if((int)c.size()+1<=N/42){vector<int> p(N);iota(p.begin(),p.end(),0);vector<pair<int,int>> q;for(int y:c)q.push_back({0,y});while(!q.empty()){auto [a,b]=q.back();q.pop_back();a=root(p,a);b=root(p,b);if(a==b)continue;p[max(a,b)]=min(a,b);for(int g=0;g<3;g++)q.push_back({t[a][g],t[b][g]});}
      vector<int> ix(N,-1);int k=0;for(int i=0;i<N;i++)if(p[i]==i)ix[i]=k++;Tab r(k);for(int i=0;i<N;i++)if(ix[i]>=0)for(int g=0;g<3;g++)r[ix[i]][g]=ix[root(p,t[i][g])];rec(norm(r),nm+" / "+word(x));}}}
int main(int n,char**v){S=v[1];allq=string(v[2])=="q";string ln;while(getline(cin,ln)){auto q=cut(ln,'|');vector<string> R={rep("ab",3),rep("ac",l),rep("bc",m)};for(auto&r:cut(q[1]))R.push_back(r);Tab t=enumerate(R,40000000);if(t.empty()){printf("%s NOT FINITE?\n",q[0].c_str());continue;}rec(t,q[0]);}}
