// forest around a loop: N, xs letters (1=b,2=c) string, seed; reads table from file (N, then 3N ints). prints words (base-4 codes) of triples in growth order
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> T3;
int main(int n,char**v){ifstream f(v[1]);int N;f>>N;vector<T3> t(N);for(auto&x:t)for(int&y:x)f>>y;string xs=v[2];mt19937 rng(atoi(v[3]));
 auto fol=[&](const vector<int>&w,int x){for(int g:w)x=t[x][g];return x;};
 int L=xs.size();vector<int> Z;for(int i=0;i<L;i++){vector<int> w;for(int j=0;j<i;j++){w.push_back(0);w.push_back(xs[j]-'0');}reverse(w.begin(),w.end());Z.push_back(fol(w,0));}
 {set<int> s(Z.begin(),Z.end());if((int)s.size()!=L){puts("NODIST");return 1;}}
 // all triples by BFS from (0, a, ab)
 T3 o={0,t[0][0],t[t[0][0]][1]};auto key=[](T3 k){sort(k.begin(),k.end());return k;};
 map<T3,pair<T3,int>> par;map<T3,int> id;vector<T3> ord;vector<pair<int,int>> pr;map<T3,int> seen;seen[o]=0;ord.push_back(o);pr.push_back({-1,-1});
 vector<T3> tri;vector<vector<int>> at(N);map<T3,int> tid;vector<array<int,3>> src; // src[tr][k] = node with first point k-th
 for(size_t i=0;i<ord.size();i++){T3 k=key(ord[i]);auto it=tid.find(k);int q;if(it==tid.end()){q=tri.size();tid[k]=q;tri.push_back(k);src.push_back({-1,-1,-1});for(int x:k)at[x].push_back(q);}else q=it->second;
  for(int j=0;j<3;j++)if(k[j]==ord[i][0]&&src[q][j]<0)src[q][j]=i;
  for(int g=0;g<3;g++){T3 m={t[ord[i][0]][g],t[ord[i][1]][g],t[ord[i][2]][g]};if(!seen.count(m)){seen[m]=ord.size();ord.push_back(m);pr.push_back({(int)i,g});}}}
 // local search: set S of triples, tree around contracted Z. comp structure recomputed by BFS when needed.
 vector<char> inZ(N,0);for(int z:Z)inZ[z]=1;vector<char> cov(N,0);for(int z:Z)cov[z]=1;int left=N-L;vector<char> used(tri.size(),0);vector<vector<int>> inc(N);
 vector<int> ch;for(size_t i=0;i<tri.size();i++)ch.push_back(i);
 // greedy
 auto tryadd=[&](int q){int c=0;for(int x:tri[q])c+=cov[x];if(used[q]||c!=1)return false;used[q]=1;for(int x:tri[q]){if(!cov[x]){cov[x]=1;left--;}inc[x].push_back(q);}return true;};
 {deque<int> Q(Z.begin(),Z.end());vector<int> pts(Z);while(pts.size()){int i=rng()%pts.size();int x=pts[i];vector<int> c;for(int q:at[x]){int k=0;for(int y:tri[q])k+=cov[y];if(k==1)c.push_back(q);}if(c.empty()){pts[i]=pts.back();pts.pop_back();continue;}int q=c[rng()%c.size()];vector<int> nw;for(int y:tri[q])if(!cov[y])nw.push_back(y);tryadd(q);for(int y:nw)pts.push_back(y);}}
 long it=0;vector<int> U;auto reU=[&]{U.clear();for(int i=0;i<N;i++)if(!cov[i])U.push_back(i);};reU();
 while(left&&it<20000000){it++;int x=U[rng()%U.size()];bool done=false;for(int q:at[x])if(tryadd(q)){done=true;break;}if(done){reU();continue;}
  // swap: triple q with x uncovered, two covered p,r : find path p..r through triples, remove a path triple whose other vertex/side is a leaf
  int q=at[x][rng()%at[x].size()];int c=0;for(int y:tri[q])c+=cov[y];if(c!=2)continue;int p=-1,r=-1;for(int y:tri[q])if(cov[y]){if(p<0)p=y;else r=y;}
  if(inZ[p]&&inZ[r])continue;
  // BFS from p over tree with Z contracted
  static vector<int> pq,st;pq.assign(N,-2);st.assign(1,p);pq[p]=-1;vector<int> pp(N,-1);bool z=false;
  for(size_t i=0;i<st.size();i++){int y=st[i];if(y==r)break;if(inZ[y]&&!z){z=true;for(int w:Z)if(pq[w]==-2){pq[w]=-3;pp[w]=y;st.push_back(w);}}for(int s:inc[y])for(int w:tri[s])if(pq[w]==-2){pq[w]=s;pp[w]=y;st.push_back(w);}}
  vector<int> cand;for(int y=r;y!=p;y=pp[y])if(pq[y]>=0){int s=pq[y];for(int w:tri[s])if(w!=y&&w!=pp[y]&&inc[w].size()==1&&!inZ[w])cand.push_back(s*3+(w==tri[s][0]?0:w==tri[s][1]?1:2));}
  if(cand.empty())continue;int z3=cand[rng()%cand.size()],s=z3/3,w=tri[s][z3%3];
  used[s]=0;for(int y:tri[s])inc[y].erase(find(inc[y].begin(),inc[y].end(),s));cov[w]=0;used[q]=1;for(int y:tri[q])inc[y].push_back(q);cov[x]=1;reU();}
 fprintf(stderr,"left %d iterations %ld triples %zu\n",left,it,tri.size());if(left)return 1;
 // growth order
 vector<char> m(N,0);vector<int> st(Z);for(int z:Z)m[z]=1;vector<char> dn(tri.size(),0);
 for(size_t i=0;i<st.size();i++)for(int q:inc[st[i]])if(!dn[q]){dn[q]=1;int k=-1;for(int j=0;j<3;j++)if(!m[tri[q][j]]){k=j;}for(int y:tri[q])if(!m[y]){m[y]=1;st.push_back(y);}
   string w;for(int i=src[q][k];pr[i].first>=0;i=pr[i].first)w+="abc"[pr[i].second];reverse(w.begin(),w.end());puts(w.c_str());}
}
