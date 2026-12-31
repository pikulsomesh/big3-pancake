// groups.cpp: ./groups out/cycles.txt seconds < in/finite.in  (name|relators). For each finite group: all its quotients in which |ac|=|bc|=5,
// D n aDa = 1 and the Cayley graph is bipartite (normal closures of single elements, repeatedly), each once, with a Hamilton cycle found by
// local search. cycles.txt has 4 lines for each: name, relators besides (ab)3,(ac)5,(bc)5, order, the cycle as a word.
#include "tc.h"
int l,m;vector<W> Dn;typedef vector<array<int,3>> TB;W rd(string t){W w;for(char c:t)w.push_back(c-'a');return w;}
int tr(const TB&t,int x,const W&w){for(int g:w)x=t[x][g];return x;}
bool qual(const TB&t){int N=t.size();for(int j=1;j<=l;j++)if((tr(t,0,pw({0,2},j))==0)!=(j==l))return false;for(int j=1;j<=m;j++)if((tr(t,0,pw({1,2},j))==0)!=(j==m))return false;
 vector<int>p(N,-1),q{0};p[0]=0;for(size_t i=0;i<q.size();i++)for(int y:t[q[i]]){if(p[y]<0){p[y]=!p[q[i]];q.push_back(y);}else if(p[y]==p[q[i]])return false;}
 set<int> d;for(auto&w:Dn)d.insert(tr(t,0,w));for(auto&y:Dn)if(!y.empty()&&d.count(tr(t,0,cat(cat({0},y),{0}))))return false;return true;}
set<string> seen;string sig(const TB&t){ // canonical: BFS relabelled table
 int N=t.size();vector<int> id(N,-1),q{0};id[0]=0;string s;for(size_t i=0;i<q.size();i++)for(int y:t[q[i]]){if(id[y]<0){id[y]=q.size();q.push_back(y);}s.append((char*)&id[y],4);}return s;}
int cntq=0;ofstream out;
string rels(const vector<W>&R){string s;for(size_t i=3;i<R.size();i++)s+=(i>3?";":"")+str(R[i]);return s;}
bool ham(const TB&t,string nm,string rl,int secs){int N=t.size();mt19937 rg(getenv("SEED")?atoi(getenv("SEED")):1);auto t0=chrono::steady_clock::now();
 // M[x] = the letter of the edge at x outside the 2-factor. Moves: alternating closed walks; the new number of cycles is computed from the cut positions.
 for(int att=0;;att++){vector<char>M(N,0);vector<int>cy(N),ps(N),len;auto cyc=[&](){fill(cy.begin(),cy.end(),-1);len.clear();for(int i=0;i<N;i++)if(cy[i]<0){int x=i,e=-1,q=0;do{cy[x]=len.size();ps[x]=q++;int g=0;while(g==M[x]||g==e)g++;x=t[x][g];e=g;}while(x!=i);len.push_back(q);}return (int)len.size();};
  {vector<int>uf(N);cyc();for(int i=0;i<N;i++)uf[i]=i;auto F=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};vector<int> H;vector<char> hs(N,0);for(int i=0;i<N;i++)if(!hs[i]){H.push_back(i);int x=i;for(int j=0;j<6;j++){hs[x]=1;x=t[x][j%2];}}shuffle(H.begin(),H.end(),rg);
   for(int h:H){int c[3],x=h;for(int j=0;j<3;j++){c[j]=F(cy[x]);x=t[t[x][0]][1];}if(c[0]==c[1]||c[0]==c[2]||c[1]==c[2])continue;uf[c[1]]=c[0];uf[c[2]]=c[0];x=h;for(int j=0;j<6;j++){M[x]=1;x=t[x][j%2];}}}
  int best=cyc();vector<int> on(N,0);int st=0;long since=0;vector<int> sm;int smb=-1;
  for(long it=0;best>1;it++){if(it%65536==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)return false;if(it>4000000000L)break;
   if(best<=30&&smb!=best){smb=best;int mx=max_element(len.begin(),len.end())-len.begin();sm.clear();for(int i=0;i<N;i++)if(cy[i]!=mx)sm.push_back(i);}
   int g=rg()%N;if(best<=30&&sm.size()&&rg()%4)g=sm[rg()%sm.size()];int f[64],k=0;st++;int x=g;bool ok=false;int L=3+rg()%14;
   if(rg()%2){int A=M[g],h=(A+1+rg()%2)%3,r=(A+h==2)?7:3;(void)r;for(int i=0;i<7;i++){if(M[x]!=A||on[x]==st)break;int y=t[x][A];if(on[y]==st)break;on[x]=on[y]=st;f[k++]=x;f[k++]=y;x=t[y][h];if(x==g){ok=true;break;}}}
   else for(int i=0;i<L;i++){if(on[x]==st)break;int y=t[x][M[x]];if(on[y]==st)break;on[x]=on[y]=st;f[k++]=x;f[k++]=y;int h=(M[y]+1+rg()%2)%3;for(int q=0;q<2;q++){if(t[y][h]==g){ok=true;break;}h=3-M[y]-h;}if(ok)break;x=t[y][h];}
   if(!ok)continue;
   // f[2i]-f[2i+1] enter the 2-factor, f[2i+1]-f[2i+2] leave it
   int ord[64],where[64];for(int i=0;i<k;i++)ord[i]=i;sort(ord,ord+k,[&](int a,int b){return cy[f[a]]!=cy[f[b]]?cy[f[a]]<cy[f[b]]:ps[f[a]]<ps[f[b]];});for(int i=0;i<k;i++)where[ord[i]]=i;
   int lo[64],hi[64],old=0;for(int i=0;i<k;){int j=i;while(j<k&&cy[f[ord[j]]]==cy[f[ord[i]]])j++;for(int q=i;q<j;q++)lo[q]=i,hi[q]=j;old++;i=j;}
   auto nxt=[&](int v){int r=(v&1)?(v+1)%k:(v+k-1)%k;int ln=len[cy[f[v]]],d=ps[f[v]]-ps[f[r]];if(d<0)d+=ln;/* d==1: go up, else down */int w=where[v];if(d==1&&ln>2){w++;if(w==hi[w-1])w=lo[w-1];}else{int w0=w;w--;if(w<lo[w0])w=hi[w0]-1;}return ord[w];};
   bool dn[64]={};int nw=0;for(int v0=0;v0<k;v0++)if(!dn[v0]){nw++;int v=v0;do{dn[v]=1;int u=nxt(v);dn[u]=1;v=u^1;}while(v!=v0);}
   int D=nw-old;if(D>0)continue;if(D==0){since++;if(since<(best>200?1L<<40:best>30?20000:300)||old==1&&rg()%4)continue;}
   int hs[64];for(int i=1;i<k;i+=2){int a=f[i],b=f[(i+1)%k],h=0;while(h==M[a]||t[a][h]!=b)h++;hs[i]=h;}for(int i=1;i<k;i+=2)M[f[i]]=M[f[(i+1)%k]]=hs[i];
   int c=cyc();if(c!=best+D){fprintf(stderr,"BUG %d %d %d\n",best,D,c);return false;}best=c;since=0;if(getenv("DBG")&&D<0)fprintf(stderr,"it %ld best %d\n",it,best);}
  if(best==1){string h;int x=0,e=-1;do{int g=0;while(g==M[x]||g==e)g++;h+="abc"[g];x=t[x][g];e=g;}while(x);
   vector<char> v(N,0);x=0;bool good=h.size()==(size_t)N;for(char c:h){if(v[x])good=false;v[x]=1;x=t[x][c-'a'];}good&=x==0;out<<nm<<"\n"<<rl<<"\n"<<N<<"\n"<<h<<"\n";out.flush();return good;}}}
void rec(const vector<W>&R,string nm,int secs){TC T;int N=T.run(R,{},60000000);if(N<0){printf("%s NOT FINITE\n",nm.c_str());return;}TB t=T.t;if(!qual(t))return;if(!seen.insert(sig(t)).second)return;cntq++;bool h=secs?ham(t,nm,rels(R),secs):false;printf("%s order %d v=%d qualifies, Hamilton cycle %s\n",nm.c_str(),N,N/(2*m),h?"FOUND+walked":"not found");fflush(stdout);
 vector<W>w(N);vector<char>s(N,0);vector<int>q{0};s[0]=1;for(size_t i=0;i<q.size();i++)for(int k=0;k<3;k++){int y=t[q[i]][k];if(!s[y]){s[y]=1;w[y]=w[q[i]];w[y].push_back(k);q.push_back(y);}}
 size_t mx=N/(2*m*(2*m+1));vector<char>dn(N,0);dn[0]=1;for(int y:q)if(!dn[y]){vector<int>c{y};dn[y]=1;for(size_t i=0;i<c.size();i++)for(int k=0;k<3;k++){int z=t[tr(t,t[0][k],w[c[i]])][k];if(!dn[z]){dn[z]=1;c.push_back(z);}}if(c.size()>=mx)continue;auto R2=R;R2.push_back(w[y]);rec(R2,nm+" + "+str(w[y]),secs);}}
// quot l m out secs relators word : quotient of the enumerated group by the normal closure of the word (must be central of order 2), Hamilton cycle on it
int main(int n,char**v){l=atoi(v[1]);m=atoi(v[2]);Dn=dih(m);out.open(v[3]);auto R=base(l,m);stringstream s(v[5]);string t;while(getline(s,t,';'))R.push_back(rd(t));TC T;int N=T.run(R,{},60000000);printf("order %d\n",N);TB a=T.t;W q=rd(v[6]);
 vector<int> cls(N,-1);int k=0;for(int i=0;i<N;i++)if(cls[i]<0){int j=tr(a,i,q);if(tr(a,j,q)!=i||j==i){puts("not order 2");return 1;}cls[i]=cls[j]=k++;}
 TB b(k);for(int i=0;i<N;i++)for(int g=0;g<3;g++){int y=cls[a[i][g]];if(i==0||true){b[cls[i]][g]=y;}}for(int i=0;i<N;i++)for(int g=0;g<3;g++)if(b[cls[i]][g]!=cls[a[i][g]]){puts("not central");return 1;}
 if(cls[0]!=0){puts("base");return 1;}printf("quotient order %d qualifies %d\n",k,(int)qual(b));printf("cycle %d\n",(int)ham(b,"quotient",string("=")+v[5]+" / "+v[6],atoi(v[4])));}
