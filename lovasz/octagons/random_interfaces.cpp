// k mixed single-planar 4-gons between circles X,Y; does a triple reach one boundary?
#include <bits/stdc++.h>
using namespace std; mt19937 R(3);
int main(){for(int k=3;k<=12;k++){long T=0,bad=0;map<vector<int>,long> h;
 for(int rep=0;rep<200000/k;rep++){// strands: oct i pos j -> circle
  vector<array<int,4>> ty(k);vector<pair<int,int>> X,Y;
  for(int i=0;i<k;i++){int t=R()%4;int s=R()%4;for(int j=0;j<4;j++){int q=(j+s)%4;ty[i][q]= t<2? (j<2?0:1): t==2?(j<3?0:1):(j<3?1:0);}
   for(int j=0;j<4;j++)(ty[i][j]?Y:X).push_back({i,j});}
  shuffle(X.begin(),X.end(),R);shuffle(Y.begin(),Y.end(),R);
  // enforce ascending for triples: sort positions of the three strands
  for(int i=0;i<k;i++)for(int z=0;z<2;z++){auto&C=z?Y:X;vector<int> pos,st;for(int p=0;p<(int)C.size();p++)if(C[p].first==i)pos.push_back(p);if(pos.size()==3){vector<int> v;for(int j=0;j<4;j++)if(ty[i][j]==z)v.push_back(j);/*cyclic ascending*/int r=R()%3;for(int a=0;a<3;a++)C[pos[a]]={i,v[(a+r)%3]};}}
  auto cnt=[&](int A){int n=0;map<pair<int,int>,pair<int,int>> nx;int c=0;for(int z=0;z<2;z++){auto&C=z?Y:X;vector<pair<int,int>> D;for(auto&s:C)if(A>>s.first&1)D.push_back(s);if(D.empty())c++;for(size_t p=0;p<D.size();p++)nx[D[p]]=D[(p+1)%D.size()];}
   set<pair<int,int>> seen;for(auto&s:nx){if(seen.count(s.first))continue;c++;auto x=s.first;while(!seen.count(x)){seen.insert(x);auto y=nx[x];x={y.first,(y.second+3)%4};}}return c;};
  bool good=false;for(int a=0;a<k&&!good;a++)for(int b=0;b<a&&!good;b++)for(int d=0;d<b&&!good;d++)if(cnt(1<<a|1<<b|1<<d)==1)good=true;
  T++;if(!good){bad++;vector<int> v(4);for(int a=0;a<k;a++)for(int b=0;b<a;b++)v[cnt(1<<a|1<<b)/2]++;h[{v[1],v[2],v[3]}]++;}}
 printf("k=%d total %ld no good triple %ld ;",k,T,bad);vector<pair<long,vector<int>>> w;for(auto&p:h)w.push_back({p.second,p.first});sort(w.rbegin(),w.rend());for(size_t i=0;i<min<size_t>(6,w.size());i++)printf(" [%d,%d,%d]x%ld",w[i].second[0],w[i].second[1],w[i].second[2],w[i].first);puts("");}}
