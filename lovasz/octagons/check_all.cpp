// read coset tables; |ab|=4; bc,ac>=3; find switch set with one cycle
// Usage: ./check_all SECONDS < quo_N.txt   (SECONDS = limit for one graph)
#include <bits/stdc++.h>
using namespace std; mt19937 R(7);
int main(int c,char**v){double lim0=atof(v[1]);int N;long tot=0,ok=0,sk=0,fail=0,hard=0;map<int,int> per;auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};
string line;while(getline(cin,line)){istringstream is(line);is>>N;vector<array<int,3>> r(N);bool good=true;for(int j=0;j<3;j++)for(int i=0;i<N;i++){int x;if(!(is>>x))good=false;r[i][j]=x-1;}if(!good)break;
 auto ord=[&](vector<int> w){int x=0,k=0;do{for(int s:w)x=r[x][s];k++;}while(x);return k;};
 int ab=ord({0,1}),bc=ord({1,2}),ac=ord({0,2});if(r[0][0]==0||r[0][1]==0||r[0][2]==0||ab!=4||bc<3||ac<3){sk++;continue;}
 tot++;per[N]++;vector<int> f(N,-1);int F=0;for(int s=0;s<N;s++)if(f[s]<0){int x=s;for(int i=0;i<4;i++){f[x]=F;x=r[x][0];f[x]=F;x=r[x][1];}F++;}
 vector<char> S(F,0);vector<int> mark(N,0);int st=0;
 auto cyc=[&]{st++;int k=0;for(int s=0;s<N;s++)if(mark[s]!=st){k++;int x=s;do{mark[x]=st;x=S[f[x]]?r[x][0]:r[x][1];mark[x]=st;x=r[x][2];}while(x!=s);}return k;};
 int best=1e9;double lim=now()+lim0;long tries=0;
 if(F<=16){for(long m=0;m<(1l<<F)&&best>1;m++){for(int i=0;i<F;i++)S[i]=m>>i&1;best=min(best,cyc());}}
 else while(best>1&&now()<lim){tries++;for(int i=0;i<F;i++)S[i]=R()&1;int cur=cyc();for(int it=0;it<60*F&&cur>1;it++){double T=1.2*(1-it/(60.0*F))+.05;int i=R()%F;S[i]^=1;int k=cyc();if(k<=cur||exp((cur-k)/T)>(R()%100000)/1e5)cur=k;else S[i]^=1;}best=min(best,cur);}
 if(tries>20)hard++;
 if(best==1)ok++;else{fail++;printf("FAIL N=%d bc=%d ac=%d abac=%d best=%d %s\n",N,bc,ac,ord({0,1,0,2}),best,F<=16?"EXACT":"heur");fflush(stdout);}
}
printf("tested %ld ok %ld fail %ld skipped %ld needing>20 restarts %ld maxN %d\n",tot,ok,fail,sk,hard,per.empty()?0:per.rbegin()->first);for(auto&p:per)printf("%d:%d ",p.first,p.second);puts("");}
