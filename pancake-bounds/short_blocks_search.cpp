// Short flip lists for k copies of every block of n pancakes: beam search on the number of missing neighbours.
// ./search n k part parts maxflips outfile [file with the blocks to do]. Called by gen_short_blocks.py.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> S;
int N;
int gaps(const S&s){int g=0;for(int i=0;i+1<N;i++)g+=abs(s[i]-s[i+1])!=1;return g+(s[N-1]!=N-1);}
struct Nd{S s;int g,par,f;};
vector<int> solve(const S&s0,int lim,int W){ // returns flips or empty
  vector<vector<Nd>> L;L.push_back({{s0,gaps(s0),-1,0}});
  auto back=[&](int d,int i){vector<int> r;for(;d>0;d--){r.push_back(L[d][i].f);i=L[d][i].par;}reverse(r.begin(),r.end());return r;};
  for(int d=0;;d++){for(size_t i=0;i<L[d].size();i++)if(L[d][i].g==0&&L[d][i].s[0]==0)return back(d,i);if(d==lim)return{-1};
    set<S> seen;vector<Nd> nx;
    for(size_t i=0;i<L[d].size();i++){auto&x=L[d][i];for(int k=2;k<=N;k++){int b=k<N?x.s[k]:N;int o=abs(x.s[k-1]-b)!=1&&!(k==N&&x.s[N-1]==N-1),w=k<N?abs(x.s[0]-b)!=1:x.s[0]!=N-1;
        int o2=k<N?abs(x.s[k-1]-b)!=1:x.s[N-1]!=N-1;int g=x.g-o2+w;if(g>x.g+ (d+1+g<=lim-0?0:-1) )continue;if(d+1+g>lim)continue;
        S t=x.s;reverse(t.begin(),t.begin()+k);if(!seen.insert(t).second)continue;nx.push_back({t,g,(int)i,k});}}
    if(nx.empty())return{-1};
    // look ahead: number of gap-removing moves from the state breaks ties
    vector<pair<int,int>> o(nx.size());for(size_t i=0;i<nx.size();i++){auto&y=nx[i];int m=0;int p=y.s[0];for(int j=1;j<N;j++)if(abs(y.s[j]-p)==1&&j>1&&abs(y.s[j]-y.s[j-1])!=1)m++;if(p==N-1&&y.s[N-1]!=N-1)m++;o[i]={y.g*4-min(m,2),(int)i};}
    if((int)o.size()>W){nth_element(o.begin(),o.begin()+W,o.end());o.resize(W);}
    vector<Nd> z;for(auto&q:o)z.push_back(nx[q.second]);L.push_back(z);}}
void perms(int n,vector<vector<int>>&o){if(n==0){o={{}};return;}vector<vector<int>>p;perms(n-1,p);o.clear();for(auto&s:p)for(int i=0;i<n;i++){auto t=s;t.insert(t.begin()+i,n-1);o.push_back(t);}}
int main(int c,char**v){int n=atoi(v[1]),k=atoi(v[2]),part=atoi(v[3]),of=atoi(v[4]),maxd=atoi(v[5]);N=n*k;vector<vector<int>> o;if(c>7){ifstream B(v[7]);string t;while(B>>t){vector<int>x;for(char ch:t)x.push_back(ch-48);o.push_back(x);}}else perms(n,o);map<int,int> h;ofstream F(v[6]);size_t a=o.size()*part/of,b=o.size()*(part+1)/of;
 for(size_t q=a;q<b;q++){S s;for(int i=0;i<k;i++)for(int x:o[q])s.push_back(i*n+x);int g=gaps(s);vector<int> r{-1};for(int W:{30,300,3000,20000}){for(int lim=g;lim<=maxd;lim++){r=solve(s,lim,W);if(r.empty()||r[0]>=0)break;}if(r.empty()||r[0]>=0)break;}
  if(!r.empty()&&r[0]<0){printf("FAIL ");for(int x:o[q])printf("%d",x);puts("");h[-1]++;F<<"x\n";continue;}
  h[r.size()]++;for(size_t i=0;i<r.size();i++)F<<(i?",":"")<<r[i];F<<"\n";}
 printf("n=%d k=%d part %d:",n,k,part);for(auto&x:h)printf(" %d:%d",x.first,x.second);puts("");}
