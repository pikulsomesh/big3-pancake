// check3.cpp: third program. Coset enumeration (HLT, own code) in the even subgroup <x,y>, x = ab, y = ac, of <a,b,c>; no shared code with relations.cpp and check2.cpp.
// An even word in a,b,c is a word in x,y: a pair of letters uv is (au)^-1 (av). Relations: x^3, y^7, (x^-1 y)^7, every given relator r (even length) and a r a.
//   ./check3 INDEX rows   stdin name|rel;rel..        index of <bc> in the even subgroup = number of points, if the enumeration ends
//   ./check3 EXCL rows    stdin name|rels         excluded (a=b, |ac| or |bc| < 7, a(bc)^j a in <bc>, fewer than 15 points), finite or open
//   ./check3 PROVE rows   stdin name|rels|word        is word = 1 in a partial table over the trivial subgroup?
#include <cstdio>
#include <vector>
#include <string>
#include <iostream>
#include <sstream>
#include <algorithm>
using namespace std;typedef vector<int> W;                    // letters 0=x 1=X 2=y 3=Y
W sub(const string&w){W r;auto h=[&](char c,bool inv){if(c=='b')r.push_back(inv?1:0);if(c=='c')r.push_back(inv?3:2);};
 for(size_t i=0;i+1<w.size();i+=2){h(w[i],1);h(w[i+1],0);}W s;for(int g:r)if(!s.empty()&&s.back()==(g^1))s.pop_back();else s.push_back(g);return s;}
W inv(const W&w){W r;for(size_t i=w.size();i--;)r.push_back(w[i]^1);return r;}
struct T{vector<int> t[4];vector<int> f;size_t dead=0,lim;vector<pair<int,int>> q;
 int fd(int x){while(f[x]!=x){f[x]=f[f[x]];x=f[x];}return x;}
 int add(){int n=f.size();f.push_back(n);for(auto&c:t)c.push_back(-1);return n;}
 void merge(int a,int b){q.push_back({a,b});while(!q.empty()){auto [x,y]=q.back();q.pop_back();x=fd(x);y=fd(y);if(x==y)continue;if(x>y)swap(x,y);f[y]=x;dead++;
   for(int g=0;g<4;g++){int z=t[g][y];if(z<0)continue;t[g][y]=-1;if(t[g^1][z]==y)t[g^1][z]=-1;z=fd(z);int u=fd(x);if(t[g][u]>=0)q.push_back({t[g][u],z});else if(t[g^1][z]>=0)q.push_back({t[g^1][z],u});else{t[g][u]=z;t[g^1][z]=u;}}}}
 int go(int x,int g){int y=t[g][x];return y<0?-1:fd(y);}
 void scan(int x,const W&w,bool fill){int i=0,j=w.size(),a=x,b=x;while(1){while(i<j){int y=go(a,w[i]);if(y<0)break;a=y;i++;}if(i==j){if(a!=b)merge(a,b);return;}while(j>i){int y=go(b,w[j-1]^1);if(y<0)break;b=y;j--;}if(i==j){if(a!=b)merge(a,b);return;}
   if(j==i+1){t[w[i]][a]=b;t[w[i]^1][b]=a;return;}if(!fill)return;int n=add();t[w[i]][a]=n;t[w[i]^1][n]=a;}}
 long run(const vector<W>&R,const vector<W>&S,size_t L){lim=L;add();for(auto&s:S)scan(0,s,true);vector<W> sh,lg;
  for(size_t x=0;x<f.size();x++){if(f[x]!=(int)x)continue;for(auto&r:R){if(f[x]!=(int)x)break;scan(x,r,true);if(f.size()>=lim)return -1;}if(f[x]==(int)x)for(int g=0;g<4;g++)if(t[g][x]<0){int n=add();t[g][x]=n;t[g^1][n]=x;}}
  return (long)f.size()-dead;}};
int main(int n,char**v){int l_=atoi(v[1]),m_=atoi(v[2]);string K=v[3],ln;size_t L=atol(v[4]);while(getline(cin,ln)){stringstream s(ln);string nm,re,w;getline(s,nm,'|');getline(s,re,'|');getline(s,w,'|');
  vector<W> R;auto rep=[](W u,int k){W r;while(k--)r.insert(r.end(),u.begin(),u.end());return r;};R.push_back(rep({0},3));R.push_back(rep({2},l_));R.push_back(rep({1,2},m_));
  {stringstream q(re);string r;while(getline(q,r,';'))if(!r.empty()){if(r.size()%2){puts("odd relator");return 1;}for(string u:{r,"a"+r+"a"}){W a=sub(u);while(a.size()>1&&a[0]==(a.back()^1))a=W(a.begin()+1,a.end()-1);if(!a.empty())R.push_back(a);}}}
  sort(R.begin(),R.end(),[](const W&a,const W&b){return a.size()<b.size();});
  if(K=="EXCL"){string ver="open";for(size_t M:{size_t(5000),size_t(50000),size_t(1000000),size_t(5000000),size_t(20000000),size_t(60000000)}){if(M>L||ver!="open")break;
     {T A;long k=A.run(R,{},M);int z=A.fd(0);auto is1=[&](const string&s0){W a=sub(s0);int x=z;for(int g:a){x=A.go(x,g);if(x<0)return false;}return x==z;};string bc,ac;if(is1("ab"))ver="excluded: a=b";
      for(int j=1;j<max(l_,m_)&&ver=="open";j++){bc+="bc";ac+="ac";if((j<m_&&is1(bc))||(j<l_&&is1(ac)))ver="excluded: order";string u="a"+bc+"a",e;if(j<m_)for(int i=0;i<m_&&ver=="open";i++,e+="bc")if(is1(u+e))ver="excluded: overlap";}
      if(ver!="open")ver+=" ("+to_string(A.f.size())+" rows)";else if(k>=0)ver="finite, even order "+to_string(k);}
     if(ver=="open"){T B;long k=B.run(R,{{1,2}},M);if(k>=0)ver=(k<2*m_+1?"excluded: only ":"finite, ")+to_string(k)+" points";}}
    printf("%s\t%s\n",nm.c_str(),ver.c_str());fflush(stdout);continue;}
  T U;if(K=="INDEX"){long k=U.run(R,{{1,2}},L);printf("%s\t%s (%zu rows)\n",nm.c_str(),k<0?"open":(to_string(k)+" points").c_str(),U.f.size());}
  else{long k=U.run(R,{},L);int z=U.fd(0);W a=sub(w);bool ok=false;for(size_t i=0;i<a.size()&&!ok;i++){int x=z;for(int g:a){x=U.go(x,g);if(x<0)break;}ok=x==z;rotate(a.begin(),a.begin()+1,a.end());}printf("%s\t%s\t%s (%zu rows)\n",nm.c_str(),w.c_str(),ok?"proved":"NOT PROVED",U.f.size());}
  fflush(stdout);}}
