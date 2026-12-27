// own count for section 7. stdin: m b2 K ; list of classes of paths ; see count57.py
#include <bits/stdc++.h>
using namespace std;
int main(){int m;while(cin>>m){int n2=2*m;vector<int> mate(n2);for(auto&x:mate)cin>>x;int c0;cin>>c0;vector<int> c1(n2);for(auto&x:c1)cin>>x;int w=n2-2;vector<vector<int>> t(n2,vector<int>(w));int mx=0;for(auto&r:t)for(auto&x:r){cin>>x;}
 mx=1+n2+n2*w;vector<int> isn(mx,-1);for(int i=0;i<n2;i++)isn[c1[i]]=i;
 map<pair<int,int>,int> G;vector<int> st(mx,-1);
 for(int A=0;A<1<<n2;A++){int z=0,b=0,d=0;for(int h=0;h<n2;h++)if(h<mate[h]){int k=(A>>h&1)+(A>>mate[h]&1);z+=k==0;b+=k==2;}
  int full=0,nw=0;for(int h=0;h<n2;h++)if(A>>h&1){d++;for(int x:t[h]){if(x!=c0&&isn[x]>=0&&!(A>>isn[x]&1))continue;full++;if(x==c0||isn[x]>=0)continue;if(st[x]!=A){st[x]=A;nw++;}}}
  int g=1+d*d-2*b-(full-nw);auto it=G.find({z,b});if(it==G.end()||it->second>g)G[{z,b}]=g;}
 cout<<G.size();for(auto&x:G)cout<<" "<<x.first.first<<" "<<x.first.second<<" "<<x.second;cout<<endl;}}
