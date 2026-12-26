// forest file secs seed [thr]: file = v, then a,b,c as permutations of the points. For many even sets S with |S| <= d/2, merges S and
// tests by a random skew matrix (rank certificate) whether unblocked triples contain the spanning forest. v even needed.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; const u64 P=2147483647ULL; mt19937_64 rng;
u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int rk(vector<vector<u64>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u64 iv=pw(A[r][c],P-2);
 for(int i=r+1;i<n;i++)if(A[i][c]){u64 f=P-A[i][c]*iv%P;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%P;}r++;}return r;}
int main(int ac,char**av){ifstream f(av[1]);int v;f>>v;vector<vector<int>>g(3,vector<int>(v));for(auto&x:g)for(int&y:x)f>>y;double secs=atof(av[2]);rng.seed(atoi(av[3]));
 set<array<int,3>>T;vector<array<int,3>>q;auto add=[&](array<int,3>t){sort(t.begin(),t.end());if(T.insert(t).second)q.push_back(t);};
 int x=g[0][0];add({0,x,g[1][x]});for(size_t i=0;i<q.size();i++)for(auto&p:g){auto t=q[i];add({p[t[0]],p[t[1]],p[t[2]]});}
 vector<set<int>>nb(v);vector<vector<int>>at(v);for(size_t i=0;i<q.size();i++)for(int a:q[i]){at[a].push_back(i);for(int b:q[i])if(a!=b)nb[a].insert(b);}
 int d=nb[0].size();double mu=at[0].size()*2.0/d;
 if(v%2){printf("v odd\n");return 0;}
 vector<int>face{0};{vector<char>s(v,0);s[0]=1;for(size_t i=0;i<face.size();i++)for(int j:{0,2}){int y=g[j][face[i]];if(!s[y]){s[y]=1;face.push_back(y);}}}
 int runs[6]={0},fails[6]={0},q1[6]={0},q2[6]={0},big=d/2-(d/2)%2;time_t t0=time(0);const char*nm[]={"face","random","nbhd","greedy","near-greedy","clique+"};
 for(int it=0;time(0)-t0<secs;it++){int kind=it%6;vector<int>S;int L=big;if(it>=12&&rng()%3==0)L=2+2*(rng()%(big/2));if(L<2)break;
  if(kind==0){if(it)continue;S=face;if((int)S.size()%2||2*(int)S.size()>d){printf("face not used: %zu\n",S.size());continue;}}
  else{vector<char>in(v,0);auto put=[&](int p){if(!in[p]&&(int)S.size()<L){in[p]=1;S.push_back(p);}};
   if(kind==2){int p=rng()%v;if(rng()%2)put(p);vector<int>n(nb[p].begin(),nb[p].end());shuffle(n.begin(),n.end(),rng);for(int y:n)put(y);}
   if(kind>=3){int s0=rng()%v;put(s0);vector<int>c(v,0),bl(q.size(),0);auto upd=[&](int p){for(int y:nb[p])c[y]++;for(int t:at[p])bl[t]++;};upd(s0);
    while((int)S.size()<L){vector<int>b;double best=-1;for(int p=0;p<v;p++)if(!in[p]){double w;if(kind==5){w=0;for(int t:at[p])w+=bl[t]==1;}else w=c[p]; if(w>best){best=w;b.clear();}if(w==best)b.push_back(p);}
     int p=(kind==4&&rng()%8==0)?*next(nb[s0].begin(),rng()%d):b[rng()%b.size()];if(in[p])continue;put(p);upd(p);}}
   while((int)S.size()<L)put(rng()%v);}
  vector<int>id(v,-1);for(int p:S)id[p]=0;int n=1;for(int p=0;p<v;p++)if(id[p]<0)id[p]=n++;
  vector<int>z(v,0),b(v,0);vector<vector<u64>>A(n,vector<u64>(n,0));
  for(auto&t:q){int c=0;for(int p:t)c+=id[p]==0;for(int p:t)if(id[p]){if(c==1)z[p]++;if(c==2)b[p]++;}if(c>1)continue;u64 r=1+rng()%(P-1);for(int i=0;i<3;i++){int x=id[t[i]],y=id[t[(i+1)%3]];A[x][y]=(A[x][y]+r)%P;A[y][x]=(A[y][x]+P-r)%P;}}
  bool f1=false,f2=false;for(int p=0;p<v;p++)if(id[p]&&b[p]&&2*(z[p]+4*b[p])>2*(int)at[0].size())f1=true;for(int p:S){int c=0;for(int y:nb[p])c+=id[y]==0;if(5*c>d)f2=true;}
  int miss=n-1-rk(A);runs[kind]++;q1[kind]+=f1;q2[kind]+=f2;if(miss){fails[kind]++;if(fails[kind]<3)printf("  miss %d kind %s |S|=%zu v=%d d=%d\n",miss,nm[kind],S.size(),v,d);}}
 printf("%s v=%d d=%d mu=%g:",av[1],v,d,mu);for(int k=0;k<6;k++)if(runs[k])printf(" %s %d runs %d fail (Q1 off %d, Q2 off %d);",nm[k],runs[k],fails[k],q1[k],q2[k]);puts("");}
