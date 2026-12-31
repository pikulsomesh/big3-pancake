// points action of <a,b,c | base, rels> on cosets of <b,c>; prints words (length <= L) that act trivially and are cyclically reduced
#include "grp/tc.h"
int main(int n,char**v){int l=atoi(v[1]),m=atoi(v[2]),L=atoi(v[4]);auto R=base(l,m);stringstream s(v[3]);string t;while(getline(s,t,';')){W w;for(char c:t)w.push_back(c-'a');R.push_back(w);}
 TC T;long N=T.run(R,{{1},{2}},80000000);printf("# %ld points\n",N);if(N<0)return 1;int B=24;mt19937 g(1);vector<int> st;for(int i=0;i<B;i++)st.push_back(g()%N);
 int h=L/2;map<vector<int>,vector<W>> F;vector<W> fr={{}};for(int d=0;d<=h;d++){vector<W> nx;for(auto&w:fr){vector<int> k=st;for(int x:w)for(int&y:k)y=T.t[y][x];F[k].push_back(w);if(d<h)for(int x=0;x<3;x++)if(w.empty()||w.back()!=x){W z=w;z.push_back(x);nx.push_back(z);}}fr=nx;if(F.size()>3000000)break;}
 int c=0;for(auto&e:F)if(e.second.size()>1)for(size_t i=1;i<e.second.size()&&c<4000;i++){W w=cat(e.second[0],inv(e.second[i]));if(w.front()==w.back())continue;bool ok=true;for(int j=0;j<N&&ok;j++){int y=j;for(int x:w)y=T.t[y][x];ok=y==j;}if(ok){printf("%s%s",c?";":"",str(w).c_str());c++;}}puts("");}
