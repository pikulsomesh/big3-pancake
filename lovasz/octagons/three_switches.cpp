// from random states: descend by single flips, then pairs, then triples; report stuck states with >=2 cycles
// Usage: ./three_switches STARTS SECONDS < quo_N.txt
#include <bits/stdc++.h>
using namespace std; mt19937 R(7);
int main(int c,char**v){int reps=atoi(v[1]);double budget=atof(v[2]);string line;map<string,long> tot;auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
vector<string> L;while(getline(cin,line))L.push_back(line);shuffle(L.begin(),L.end(),R);
for(auto&line:L){if(now()-t0>budget)break;istringstream is(line);int N;is>>N;vector<array<int,3>> r(N);for(int j=0;j<3;j++)for(int i=0;i<N;i++){int x;is>>x;r[i][j]=x-1;}
 auto ord=[&](vector<int> w){int x=0,k=0;do{for(int s:w)x=r[x][s];k++;}while(x);return k;};
 int ab=ord({0,1}),bc=ord({1,2}),ac=ord({0,2});if(r[0][0]==0||r[0][1]==0||r[0][2]==0||ab!=4||bc<3||ac<3)continue;
 vector<int> f(N,-1);int F=0;for(int s=0;s<N;s++)if(f[s]<0){int x=s;for(int i=0;i<4;i++){f[x]=F;x=r[x][0];f[x]=F;x=r[x][1];}F++;}
 vector<char> S(F,0);vector<int> mark(N,0);int st=0;
 auto cyc=[&]{st++;int k=0;for(int s=0;s<N;s++)if(mark[s]!=st){k++;int x=s;do{mark[x]=st;x=S[f[x]]?r[x][0]:r[x][1];mark[x]=st;x=r[x][2];}while(x!=s);}return k;};
 for(int rep=0;rep<reps;rep++){for(int i=0;i<F;i++)S[i]=R()&1;int cur=cyc();int lev=0;
  while(cur>1){bool im=false;for(int i=0;i<F&&!im;i++){S[i]^=1;int k=cyc();if(k<cur){cur=k;im=true;}else S[i]^=1;}
   if(!im){lev=max(lev,2);for(int i=0;i<F&&!im;i++)for(int j=0;j<i&&!im;j++){S[i]^=1;S[j]^=1;int k=cyc();if(k<cur){cur=k;im=true;}else{S[i]^=1;S[j]^=1;}}}
   if(!im){lev=3;for(int i=0;i<F&&!im;i++)for(int j=0;j<i&&!im;j++)for(int l=0;l<j&&!im;l++){S[i]^=1;S[j]^=1;S[l]^=1;int k=cyc();if(k<cur){cur=k;im=true;}else{S[i]^=1;S[j]^=1;S[l]^=1;}}}
   if(!im)break;}
  if(cur>1){tot["stuck"]++;printf("stuck N=%d bc=%d ac=%d m=%d\n",N,bc,ac,cur);}else tot["lev"+to_string(lev)]++;}}
for(auto&p:tot)printf("%s:%ld ",p.first.c_str(),p.second);puts("");}
