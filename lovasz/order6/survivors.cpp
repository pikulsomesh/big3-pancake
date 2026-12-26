// For a relation that survives in enumerate.cpp: the group E, all its quotients that still qualify, and a Hamilton cycle.
// Usage: ./survivors l m relator outfile [seed]
// "Qualify" = |ac|=l, |bc|=m, bipartite, D n aDa = 1, at least 2m+1 points. Every nontrivial normal subgroup contains the
// normal closure of one element, and failing to qualify is inherited by quotients, so it is enough to test normal closures of single elements.
// outfile: "l m |E|", relator, then the Hamilton cycle as a word in a,b,c. verify.py checks it independently.
#include "tc.h"
int l,m;vector<W> Dn;typedef vector<array<int,3>> TB;
int tr(const TB&t,int x,const W&w){for(int g:w)x=t[x][g];return x;}
string qual(const TB&t){ int N=t.size();
 for(int j=1;j<=l;j++)if((tr(t,0,pw({0,2},j))==0)!=(j==l))return "|ac| wrong"; for(int j=1;j<=m;j++)if((tr(t,0,pw({1,2},j))==0)!=(j==m))return "|bc| wrong";
 vector<int>p(N,-1),q{0};p[0]=0;for(size_t i=0;i<q.size();i++)for(int y:t[q[i]]){if(p[y]<0){p[y]=!p[q[i]];q.push_back(y);}else if(p[y]==p[q[i]])return "not bipartite";}
 set<int> d;for(auto&w:Dn)d.insert(tr(t,0,w));for(auto&y:Dn)if(!y.empty()&&d.count(tr(t,0,cat(cat({0},y),{0}))))return "D n aDa != 1";
 if(N<2*m*(2*m+1))return "too few points";return "";}
int main(int n,char**v){l=atoi(v[1]);m=atoi(v[2]);string rs=v[3];mt19937 rg(n>5?atoi(v[5]):1);Dn=dih(m);W r;for(char c:rs)r.push_back(c-'a');
 auto R=base(l,m);R.push_back(r);TC T;int N=T.run(R,{},4000000);TB t=T.t;string s=qual(t);printf("%d %d %s: |E|=%d points=%d %s\n",l,m,rs.c_str(),N,N/(2*m),s.empty()?"qualifies":s.c_str());
 // normal closures: only |N| <= |E|/(2m(2m+1)) matters, so the conjugacy class of the element is at most that large
 size_t mx=N/(2*m*(2*m+1));vector<W> w(N);vector<char>seen(N,0);vector<int>q{0};seen[0]=1;for(size_t i=0;i<q.size();i++)for(int k=0;k<3;k++){int y=t[q[i]][k];if(!seen[y]){seen[y]=1;w[y]=w[q[i]];w[y].push_back(k);q.push_back(y);}}
 vector<char>done(N,0);done[0]=1;map<string,int>H;int classes=0;for(int y=1;y<N;y++)if(!done[y]){classes++;vector<int>c{y};done[y]=1;for(size_t i=0;i<c.size();i++)for(int k=0;k<3;k++){int z=tr(t,t[0][k],w[c[i]]);z=t[z][k];if(!done[z]){done[z]=1;c.push_back(z);}}
   if(c.size()>=mx){H["class too large"]++;continue;} auto R2=R;R2.push_back(w[y]);TC U;int o=U.run(R2,{},4000000);string z=qual(U.t);if(z.empty()){printf("  QUOTIENT QUALIFIES order %d, extra relation %s\n",o,str(w[y]).c_str());H["QUALIFIES"]++;}else H["quotient of order "+to_string(o)+": "+z]++;}
 printf("  %d classes of nontrivial elements:",classes);for(auto&h:H)printf(" %s: %d;",h.first.c_str(),h.second);puts("");
 // Hamilton cycle: local search. State = perfect matching left out of the 2-factor; switch hexagons and even faces where it alternates.
 vector<char> M(N,0);vector<int> cy(N);auto cyc=[&](){fill(cy.begin(),cy.end(),-1);int c=0;for(int i=0;i<N;i++)if(cy[i]<0){int x=i,e=-1;do{cy[x]=c;int g=0;while(g==M[x]||g==e)g++;x=t[x][g];e=g;}while(x!=i);c++;}return c;};
 int best=cyc();long it=0;for(;best>1&&it<20000000;it++){int g=rg()%N,k=rg()%8;int A=0,B=1,len=6;if(k==0&&l%2==0){A=0;B=2;len=2*l;}else if(k==1&&m%2==0){A=1;B=2;len=2*m;}
   if(M[g]==B)swap(A,B);if(M[g]!=A)continue;int x=g;bool ok=true;vector<int>f;for(int i=0;i<len/2;i++){ok&=M[x]==A;f.push_back(x);x=t[x][A];f.push_back(x);x=t[x][B];ok&=M[x]==A;}if(!ok)continue;
   set<int> cs;for(int z:f)cs.insert(cy[z]);if(cs.size()==1&&rg()%20)continue; for(int z:f)M[z]=B;int c=cyc();if(c<=best+(rg()%2000==0?2:0))best=c;else{for(int z:f)M[z]=A;cyc();}}
 if(best!=1){printf("  no Hamilton cycle found (%d cycles left)\n",best);return 1;}
 string h;int x=0,e=-1;do{int g=0;while(g==M[x]||g==e)g++;h+="abc"[g];x=t[x][g];e=g;}while(x);ofstream o(v[4]);o<<l<<" "<<m<<" "<<N<<"\n"<<rs<<"\n"<<h<<"\n";printf("  Hamilton cycle of length %zu written after %ld steps\n",h.size(),it);}
