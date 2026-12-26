// Every coset enumeration used in ORDER6.md, with the reason why each relation is excluded.
// Usage: ./enumerate STEP l m [L]     STEP = J (section 4.1), BL (4.2), TRI (4.4), PAIRS (4.5), OV (6)
// Output, tab separated: step, l, m, relator, index of <b,c> (- if not closed), order, verdict
// Verdict "excluded: ..." means: in the group E given by the relations, and so in every quotient of it,
// |bc|<m, or |ac|<l, or D n aDa != 1, or fewer than 2m+1 points. "SURVIVES" means none of these was shown.
#include "tc.h"
int l,m; size_t L=100000; vector<W> Dn; map<string,int> cnt; string step;
int tr(TC&T,const W&w){int x=T.fd(0);for(int g:w){int y=T.t[x][g];if(y<0)return -1;x=T.fd(y);}return x;}
string shown(TC&T){ int z=T.fd(0);
  for(int j=1;j<l;j++)if(tr(T,pw({0,2},j))==z)return "(ac)^"+to_string(j)+" = 1";
  for(int j=1;j<m;j++)if(tr(T,pw({1,2},j))==z)return "(bc)^"+to_string(j)+" = 1";
  for(auto&y:Dn)if(!y.empty()){int x=tr(T,cat(cat({0},y),{0}));if(x<0)continue;for(auto&w:Dn)if(tr(T,w)==x)return "a("+str(y)+")a = "+(w.empty()?"1":str(w));}
  return "";}
bool test(const vector<W>&X,string name){ auto R=base(l,m);for(auto&x:X)R.push_back(x); TC T;long k=T.run(R,{{1},{2}},L);string o="-",ver;
  if(k>=0){TC U;long N=U.run(R,{},40*L);if(N<0){ver="SURVIVES (order not found)";}else{o=to_string(N);string s=shown(U);
      if(!s.empty())ver="excluded: "+s;else if(k<2*m+1)ver="excluded: only "+to_string(k)+" points";else ver="SURVIVES";}}
  else for(size_t lim:{size_t(20000),size_t(300000),size_t(3000000)}){TC U;U.run(R,{},lim);string s=shown(U);if(!s.empty()){ver="excluded: "+s;break;}ver="SURVIVES (not closed)";}
  printf("%s\t%d\t%d\t%s\t%s\t%s\t%s\n",step.c_str(),l,m,name.c_str(),k<0?"-":to_string(k).c_str(),o.c_str(),ver.c_str());
  bool s=ver[0]=='S';cnt[s?"SURVIVES":k<0?"excluded, not closed":"excluded, closed"]++;return s;}
bool t1(const W&w){return test({w},str(w));}
int main(int n,char**v){step=v[1];l=atoi(v[2]);m=atoi(v[3]);if(n>4)L=atol(v[4]);Dn=dih(m);
 if(step=="J")for(int i=2;i<=l/2;i++)for(auto&x:Dn)for(auto&y:Dn){if((x.size()+y.size())%2==0)continue;t1(cat(cat(cat(pw({0,2},i),inv(y)),{0}),inv(x)));} // (ac)^i = x a y
 if(step=="BL")for(int i=1;i<l;i++)for(auto&y:Dn)if(y.size()%2==0)t1(cat(cat(cat({0,1},pw({0,2},i)),{1,0}),inv(y))); // ab(ac)^i ba = y
 if(step=="TRI")for(auto&y:Dn)for(auto&z:Dn)for(auto&w:Dn){if((y.size()+z.size()+w.size())%2==0||y.empty()||z.empty()||w.empty())continue; t1(cat(cat(cat(cat(cat({0},y),{0}),z),{0}),w));} // ayazaw = 1
 if(step=="PAIRS"){vector<W> S; for(int k=1;k<m-1;k++)S.push_back(pw(cat({0},cat(pw({1,2},k),{1})),3)); // (as)^3, s=(bc)^k b, not b, not c
   if(m==7){auto T3=[&](W y,W z,W w){S.push_back(cat(cat(cat(cat(cat({0},y),{0}),z),{0}),w));};auto r=[&](int k){return pw({1,2},k);};auto s=[&](int k){return cat(r(k),{1});};
     T3(r(2),s(3),r(5));T3(s(1),r(4),r(3));}
   for(size_t i=0;i<S.size();i++)for(size_t j=i+1;j<S.size();j++)test({S[i],S[j]},str(S[i])+" , "+str(S[j]));}
 if(step=="OV"){auto Dl=dih(l);for(auto&w:Dl)for(int&g:w)if(g==1)g=0; for(auto&x:Dl)for(auto&y:Dl)if(!x.empty()&&!y.empty()&&(x.size()+y.size())%2==0)t1(cat(cat(cat({1},y),{1}),inv(x)));} // b y b = x in <a,c>
 int tot=0;for(auto&c:cnt)tot+=c.second;printf("# %s l=%d m=%d: %d relations",step.c_str(),l,m,tot);for(auto&c:cnt)printf("; %s: %d",c.first.c_str(),c.second);puts("");}
