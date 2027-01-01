// Finds the certificates for the shapes of ShapeList.lean (see SHAPES.md). Called by gen_shapes.py; reads shapes.txt and writes
// ShapeTabs.body and ShapeLists.body. Nothing here has to be trusted: Lean checks the result.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef pair<int,int> P2; typedef unsigned __int128 B;
int k;vector<V> blk;map<int,int> up;vector<vector<array<int,3>>> st;string nm;
struct Plan{V sg;vector<V> rows;};const int UNK=-2,NON=-1;
struct Arr{int dir;V pos;};
static bool bt(int n,int i,V L,V&pos,const V&need){
  {V ad(2*n,-1);for(size_t j=0;j+1<L.size();j++){ad[L[j]^1]=L[j+1];ad[L[j+1]]=L[j]^1;}for(int t:L)for(int s:{t,t^1})if(need[s]>=0&&need[s]/2>i&&ad[s]!=need[s])return false;}
  if(i<0)return true;
  for(int p=0;p<=(int)L.size();p++){V N;for(int j=p-1;j>=0;j--)N.push_back(L[j]^1);N.push_back(2*i+1);for(size_t j=p;j<L.size();j++)N.push_back(L[j]);pos[i]=p;if(bt(n,i-1,N,pos,need))return true;}return false;}
map<V,Arr> lmemo;
const Arr& arrange(int n,const V&need){auto it=lmemo.find(need);if(it!=lmemo.end())return it->second;V pos(n);Arr A{-1,{}};if(bt(n,n-1,{},pos,need))A={0,pos};else{V nd(2*n,-1);auto f=[&](int t){return 2*(n-1-t/2)+(1-(t&1));};for(int t=0;t<2*n;t++)if(need[t]>=0)nd[f(t)]=f(need[t]);if(bt(n,n-1,{},pos,nd))A={1,pos};}return lmemo[need]=A;}
static bool cyc0(const V&M,int t,int u){int c=t^1;while(true){if(c==u)return true;int m=M[c];if(m<0)return false;if(m==u)return false;c=m^1;}}
// tables
struct Tab{int n;V F;vector<vector<P2>> bad;long tree=0;int id;};map<pair<int,V>,Tab*> tabs;vector<Tab*> tl;
// minimal bad sets over F by dfs on levels
Tab* getTab(int n,const V&F){auto key=make_pair(n,F);auto it=tabs.find(key);if(it!=tabs.end())return it->second;Tab*T=new Tab;T->n=n;T->F=F;T->id=tl.size();tl.push_back(T);tabs[key]=T;
  typedef vector<P2> S;set<S> cur={{}};if(arrange(n,F).dir<0){T->bad.push_back({});return T;}
  while(!cur.empty()){set<S> nx,seen;for(auto&q:cur){V M=F;for(auto&x:q)M[x.first]=x.second,M[x.second]=x.first;for(int a=0;a<2*n;a++)if(M[a]<0)for(int b=a+1;b<2*n;b++)if(M[b]<0&&!cyc0(M,a,b)){auto r=q;r.push_back({a,b});sort(r.begin(),r.end());if(!seen.insert(r).second)continue;V N=M;N[a]=b;N[b]=a;if(arrange(n,N).dir>=0){nx.insert(r);continue;}bool mi=true;for(size_t i=0;i<r.size()&&mi;i++){auto w=r;w.erase(w.begin()+i);if(!cur.count(w))mi=false;}if(mi)T->bad.push_back(r);}}cur.swap(nx);}
  return T;}
// table tree size
long ttree(Tab*T,V&M,const vector<B>&bm){auto bit=[&](int a,int b){return (B)1;};(void)bit;
  for(auto&p:T->bad){bool a=true;for(auto&x:p)if(M[x.first]!=x.second){a=false;break;}if(a)return 1;}
  int w=-1,bn=99;for(int t=0;t<2*T->n;t++)if(M[t]==UNK){int c=0;for(int v=0;v<2*T->n;v++)if(v!=t&&M[v]==UNK&&!cyc0(M,t,v))c++;if(c<bn)bn=c,w=t;}
  if(w<0)return 1;long s=1;for(int v=0;v<2*T->n;v++)if(v!=w&&M[v]==UNK&&!cyc0(M,w,v)){M[w]=v;M[v]=w;s+=ttree(T,M,bm);M[w]=M[v]=UNK;}M[w]=NON;s+=ttree(T,M,bm);M[w]=UNK;return s;}
static void ttemit(Tab*T,V&M,ostream&o){for(size_t i=0;i<T->bad.size();i++){bool a=true;for(auto&x:T->bad[i])if(M[x.first]!=x.second){a=false;break;}if(a){o<<"lf "<<i+2<<" []";return;}}
  int w=-1,bn=99;int m=2*T->n;for(int t=0;t<m;t++)if(M[t]==UNK){int c=0;for(int v=0;v<m;v++)if(v!=t&&M[v]==UNK&&!cyc0(M,t,v))c++;if(c<bn)bn=c,w=t;}
  if(w<0){V N=M;auto&A=arrange(T->n,N);if(A.dir<0){puts("NO ARR");exit(1);}o<<"lf "<<A.dir<<" [";for(size_t i=0;i<A.pos.size();i++)o<<(i?",":"")<<A.pos[i];o<<"]";return;}
  o<<"br "<<w<<" (";int par=1;for(int v=0;v<m;v++){if(v!=w&&M[v]==UNK&&!cyc0(M,w,v)){M[w]=v;M[v]=w;o<<"cs (";ttemit(T,M,o);o<<") (";M[w]=M[v]=UNK;}else o<<"sk (";par++;}M[w]=NON;o<<"fin (";ttemit(T,M,o);o<<")";M[w]=UNK;while(par--)o<<")";}
// plan orders prepared
struct RJ{V r,xl,idx;vector<char> dead;Tab*T;};struct PO{int uid;int p;V o;vector<RJ> rj;};vector<PO> pos_;vector<Plan> plans;
int walk(const V&M,const V&xl,int t,int&w){while(true){int u=M[t];if(u==UNK){w=t;return UNK;}if(u==NON)return NON;if(xl[u]<0)return u;t=xl[u];}}
// count possible bad patterns; add involvement
long badc(const RJ&R,const V&M,vector<long>*sc,long cap){int n=R.r.size();V res(2*n),fr(2*n,-1);for(int i=0;i<n;i++)for(int s=0;s<2;s++){int t=s?R.r[i]:R.r[i]^1,w=-1;int u=walk(M,R.xl,t,w);res[2*i+s]=u==UNK?UNK:(u>=0&&R.idx[u]>=0)?R.idx[u]:NON;fr[2*i+s]=w;}
  int bb=-1;auto noBB=[&]{if(bb<0){bb=1;for(int p=0;p<2*k&&bb;p+=2)if(R.xl[p]>=0&&M[p]==UNK){int w;int u=walk(M,R.xl,R.xl[p],w);if(u==NON)continue;if(u==UNK){if(!(w&1))bb=0;}else{int w2=-1;if(walk(M,R.xl,u,w2)!=UNK||(w2&1))bb=0;}}}return bb;};
  long c=0;for(auto&p:R.T->bad){bool a=true,re=true;for(auto&x:p){int y=res[x.first];if(y==x.second)continue;re=false;if(y==UNK&&res[x.second]==UNK&&!((fr[x.first]&1)&&(fr[x.second]&1)&&noBB()))continue;a=false;break;}if(a&&re)return 1000000;if(a){c++;if(sc)for(auto&x:p)if(res[x.first]==UNK)(*sc)[fr[x.first]]++,(*sc)[fr[x.second]]++;if(c>=cap)return c;}}return c;}
static ofstream FT_("ShapeTabs.body"),FS_("ShapeLists.body");static map<int,int> tno;static vector<Tab*> tused;static ostringstream cert;static vector<pair<int,int>> usedP;static map<int,int> pno;static vector<string> pstr;
static int tnum(Tab*T){auto it=tno.find(T->id);if(it!=tno.end())return it->second;int x=tused.size();tused.push_back(T);return tno[T->id]=x;}
long nodes,leaves;map<int,long> useT;
bool stuck(const V&M){for(auto&P:st){bool a=true;for(auto&x:P)if(M[2*x[0]]!=(x[2]?2*x[1]+1:2*x[1]))a=false;if(a)return true;}return false;}
int HH=0;
bool dfs(V&M){nodes++;{int si=-1;for(size_t i=0;i<st.size()&&si<0;i++){bool a=true;for(auto&x:st[i])if(M[2*x[0]]!=(x[2]?2*x[1]+1:2*x[1]))a=false;if(a)si=i;}if(si>=0){cert<<"lf "<<2*si<<" []";return true;}}long best=LONG_MAX;int bi=-1;for(size_t i=0;i<pos_.size();i++){long c=0;for(auto&R:pos_[i].rj){c+=badc(R,M,nullptr,best-c);if(c>=best)break;}if(c<best){best=c;bi=i;if(!c)break;}}
  if(best==0){leaves++;for(auto&R:pos_[bi].rj)useT[R.T->id]++;int id=pos_[bi].uid;if(!pno.count(id)){ostringstream q;q<<"⟨[";bool c=false;auto&pl=plans[pos_[bi].p];for(int i=0;i<k;i++)if(pl.sg[i]==1){q<<(c?",":"")<<i;c=true;}q<<"], [";for(size_t j=0;j<pos_[bi].rj.size();j++){q<<(j?", [":"[");auto&r=pos_[bi].rj[j].r;for(size_t i=0;i<r.size();i++)q<<(i?",":"")<<r[i];q<<"]";}q<<"], [";for(size_t j=0;j<pos_[bi].rj.size();j++)q<<(j?",":"")<<tnum(pos_[bi].rj[j].T);q<<"]⟩";int x=pstr.size();pno[id]=x;pstr.push_back(q.str());}cert<<"lf "<<2*pno[id]+1<<" []";swap(pos_[bi],pos_[bi/2]);return true;}
  vector<long> sc(2*k,0);for(auto&R:pos_[bi].rj)badc(R,M,&sc,LONG_MAX);int b=-1;double bz=-1;for(int t=0;t<2*k;t++)if(M[t]==UNK&&(sc[t]||HH==9)){int n=1;for(int v=0;v<2*k;v++)if(v!=t&&M[v]==UNK&&!((v&1)&&(t&1))&&!cyc0(M,t,v))n++;double z=HH==0?(double)sc[t]/n:(double)sc[t];if(z>bz)bz=z,b=t;}
  if(b<0){puts("STUCK");return false;}
  cert<<"br "<<b<<" (";int par=1;for(int v=0;v<2*k;v++){if(v!=b&&M[v]==UNK&&!((v&1)&&(b&1))&&!cyc0(M,b,v)){M[b]=v;M[v]=b;cert<<"cs (";bool r=dfs(M);cert<<") (";M[b]=M[v]=UNK;if(!r)return false;}else cert<<"sk (";par++;}
  M[b]=NON;cert<<"fin (";bool r=dfs(M);cert<<")";M[b]=UNK;while(par--)cert<<")";return r;}
int main(int c,char**v){string only="all";string l;ifstream f("shapes.txt");while(getline(f,l)){stringstream s(l);s>>nm>>k;int n;s>>n;blk.clear();up.clear();st.clear();plans.clear();pos_.clear();nodes=leaves=0;useT.clear();
  for(int i=0;i<n;i++){int m;s>>m;V b(m);for(int&x:b)s>>x;blk.push_back(b);}s>>n;for(int i=0;i<n;i++){int a,b;s>>a>>b;up[a]=b;}s>>n;for(int i=0;i<n;i++){int m;s>>m;vector<array<int,3>> p(m);for(auto&x:p)s>>x[0]>>x[1]>>x[2];st.push_back(p);}
  if(only!="all"&&only!=nm)continue;
  int tot=0;for(auto&b:blk)tot+=b.size()-2;for(int m=0;m<1<<tot;m++){V ct(2*k,-1);V sg(k,0);int q=0;bool ok=true;for(auto&b:blk){for(size_t i=0;i<b.size();i++)sg[b[i]]=i==0?0:i+1==b.size()?1:(m>>q++)&1;for(size_t i=0;i+1<b.size();i++){int x=sg[b[i]]?2*up.at(b[i]):2*b[i]+1;int y=sg[b[i+1]]?2*b[i+1]+1:2*up.at(b[i+1]);if(ct[x]>=0||ct[y]>=0||x==y||(x^1)==y){ok=false;break;}ct[x]=y;ct[y]=x;}if(!ok)break;}if(!ok)continue;
    Plan p;p.sg=sg;vector<char> vis(2*k,0);int cn=0;for(int t=0;t<2*k;t++)if(!vis[t]&&ct[t]<0){V r;int i=t;while(true){vis[i]=vis[i^1]=1;cn++;r.push_back(i^1);if(ct[i^1]<0)break;i=ct[i^1];}p.rows.push_back(r);}if(cn==k)plans.push_back(p);}
  V M(2*k,UNK);for(auto&u:up)M[2*u.second]=2*u.first+1,M[2*u.first+1]=2*u.second;
  auto t0=clock();
  for(size_t pi=0;pi<plans.size();pi++){auto&p=plans[pi];V o(p.rows.size());iota(o.begin(),o.end(),0);do{PO P;P.uid=pos_.size();P.p=pi;P.o=o;bool ok=true;for(size_t j=0;j<o.size();j++){RJ R;R.r=p.rows[o[j]];R.xl.assign(2*k,-1);R.idx.assign(2*k,-1);for(size_t a=0;a<o.size();a++){auto&r=p.rows[o[a]];if(a<j)for(size_t i=0;i+1<r.size();i++){R.xl[r[i]]=r[i+1]^1;R.xl[r[i+1]^1]=r[i];}else if(a>j)for(int x:r)R.xl[x]=x^1,R.xl[x^1]=x;else for(size_t i=0;i<r.size();i++)R.idx[r[i]]=2*i+1,R.idx[r[i]^1]=2*i;}
      int N=R.r.size();V F(2*N,UNK);if(N>=6)for(int i=0;i<N;i++)for(int s=0;s<2;s++){int w;int u=walk(M,R.xl,s?R.r[i]:R.r[i]^1,w);if(u>=0&&R.idx[u]>=0)F[2*i+s]=R.idx[u];}
      R.T=getTab(N,F);if(R.T->bad.size()&&R.T->bad[0].empty())ok=false;P.rj.push_back(R);}if(ok)pos_.push_back(P);}while(next_permutation(o.begin(),o.end()));}
  double tt=(clock()-t0)/1e6;t0=clock();cert.str("");pno.clear();pstr.clear();bool r=dfs(M);{FS_<<"def P_"<<nm<<" : List Plan := [";for(size_t i=0;i<pstr.size();i++)FS_<<(i?",\n  ":"")<<pstr[i];FS_<<"]\n";string q=cert.str();string w;int col=0;for(char ch:q){if(ch==' '&&col>140){w+="\n  ";col=2;}else{w+=ch;col++;}}FS_<<"def C_"<<nm<<" : Tree :=\n  "<<w<<"\ntheorem "<<nm<<"_good : Shape."<<nm<<".Good := good_of_cert (Ts := tabs) (Ps := P_"<<nm<<") (c := C_"<<nm<<") tabs_sound (by decide +kernel)\n\n";}printf("%-6s %s planorders %zu nodes %ld leaves %ld tables used %zu  %.1fs+%.1fs\n",nm.c_str(),r?"ok":"BAD",pos_.size(),nodes,leaves,useT.size(),tt,(clock()-t0)/1e6);
  for(auto&u:useT){auto T=tl[u.first];if(!T->tree&&T->n>=2){V M2=T->F;T->tree=ttree(T,M2,{});int fc=0;for(int x:T->F)fc+=x>=0;printf("    table %d: n=%d fixed %d bad %zu tree %ld\n",T->id,T->n,fc/2,T->bad.size(),T->tree);}}fflush(stdout);}
 for(size_t i=0;i<tused.size();i++){auto T=tused[i];FT_<<"def T"<<i<<" : Tab := ⟨"<<T->n<<", [";bool c=false;for(int a=0;a<2*T->n;a++)if(T->F[a]>a){FT_<<(c?",":"")<<"("<<a<<","<<T->F[a]<<")";c=true;}FT_<<"],\n  [";int col=0;for(size_t j=0;j<T->bad.size();j++){ostringstream q;q<<"[";for(size_t h=0;h<T->bad[j].size();h++)q<<(h?",":"")<<"("<<T->bad[j][h].first<<","<<T->bad[j][h].second<<")";q<<"]";FT_<<(j?",":"");if(col>130){FT_<<"\n   ";col=0;}FT_<<q.str();col+=q.str().size();}FT_<<"]⟩\n";
  ostringstream o;V M=T->F;ttemit(T,M,o);string w;col=0;for(char ch:o.str()){if(ch==' '&&col>140){w+="\n  ";col=2;}else{w+=ch;col++;}}FT_<<"def C"<<i<<" : Tree :=\n  "<<w<<"\ntheorem T"<<i<<"_sound : T"<<i<<".Sound := tab_sound (c := C"<<i<<") (by decide +kernel)\n\n";}
 FT_<<"def tabs : List Tab := [";for(size_t i=0;i<tused.size();i++)FT_<<(i?", ":"")<<"T"<<i;FT_<<"]\n";FT_<<"theorem tabs_sound : ∀ T ∈ tabs, T.Sound := by\n  intro T hT\n  simp only [tabs, List.mem_cons, List.not_mem_nil, or_false] at hT\n  rcases hT with ";for(size_t i=0;i<tused.size();i++)FT_<<(i?" | ":"")<<"rfl";FT_<<"\n";for(size_t i=0;i<tused.size();i++)FT_<<"  · exact T"<<i<<"_sound\n";}
