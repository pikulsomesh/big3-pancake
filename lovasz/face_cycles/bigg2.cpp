// Search for failures with lb<db and many cycles g on the face. G in Q x Dih_n, a,b->s, c->st.
// usage: bigg mode param maxorder seconds seed ; prints every group with lb<db and g>1 (fail lines marked)
#include "facelib.h"
int main(int c,char**v){string mode=v[1];int k=atoi(v[2]),maxo=atoi(v[3]);double secs=atof(v[4]);R.seed(atoi(v[5]));maxcyc=2500;
 auto t0=chrono::steady_clock::now();set<V> seen,seenQ;
 auto mul=[&](const V&a,const V&b){V r(a.size());for(size_t i=0;i<a.size();i++)r[i]=a[b[i]];return r;};
 auto oo=[&](V p){int n=p.size(),r=1;vector<char>s(n,0);for(int i=0;i<n;i++)if(!s[i]){int L=0,x=i;while(!s[x]){s[x]=1;x=p[x];L++;}r=r/__gcd(r,L)*L;}return r;};
 auto rinv=[&](){V p;if(mode=="sym"){p.resize(k);iota(p.begin(),p.end(),0);V q=p;shuffle(q.begin(),q.end(),R);int t=1+R()%(k/2);for(int i=0;i<t;i++)swap(p[q[2*i]],p[q[2*i+1]]);return p;}
  int q=k;p.resize(q+1);while(1){int x=R()%q,y=R()%q,w=R()%q;int det=((-(x*x)-y*w)%q+q)%q;if(!det)continue;
   for(int i=0;i<=q;i++){int nu,de;if(i==q){nu=x;de=w;}else{nu=(x*i+y)%q;de=(w*i+q-x)%q;}if(de==0)p[i]=q;else{int iv=1;for(int e=q-2,b=de;e;e>>=1,b=b*b%q)if(e&1)iv=iv*b%q;p[i]=nu*iv%q;}}return p;}};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){V g[3];g[0]=rinv();do g[1]=rinv();while(oo(mul(g[0],g[1]))!=3);g[2]=rinv();
  int m=oo(mul(g[1],g[2])),l=oo(mul(g[0],g[2]));if(m<3||l<3)continue;Grp Q;if(!gen(g,1,maxo/8,Q,0))continue;Res q0=test(Q,0,1,false);
  V kq{Q.N,m,l,q0.v,q0.d,q0.J};if(!seenQ.insert(kq).second)continue;
  int L=l/__gcd(l,m)*m;set<int> ns;
  for(int M:{l-1,m-1,L-1,2*l-1,2*m-1,2*L-1,l+1,m+1,L+1})for(int t=2;t<=M;t++)if(M%t==0)for(int w:{1,2,l,m,L,2*l,2*m,l/2,m/2})if(w>0)ns.insert(t*w);
  for(int n:ns){if((ll)n*Q.N>4LL*maxo)continue;Grp G;if(!gen(g,n,maxo,G,1))continue;
   for(int s=0;s<2;s++){Res a=test(G,s,1-s,false);if(a.m%2||a.l%2||a.m<6||a.l<6||a.v%2||(G.N/(2*a.l))%2)continue;if(a.lb>=a.db||a.g<2)continue;
    V key{G.N,s,n,a.m,a.l,a.k,a.g,a.v,a.lp,a.lb,a.db};if(!seen.insert(key).second)continue;a=test(G,s,1-s,true);
    printf("%s G=%d Q=%d n=%d s=%d m=%d l=%d k=%d g=%d U=%d lp=%d v=%d d=%d lb=%d vb=%d db=%d J=%d N=%d mu=%d ok=%d :",a.ok==0?(a.g>a.v-a.lp?"FAIL*":"FAIL+"):"fine",G.N,Q.N,n,s,a.m,a.l,a.k,a.g,a.v-a.lp,a.lp,a.v,a.d,a.lb,a.vb,a.db,a.J,a.NN,a.mu,a.ok);
    if(a.g>a.v-a.lp&&a.d>=7)for(int j=0;j<3;j++){for(int x:g[j])printf(" %d",x);printf(" /");}puts("");fflush(stdout);}}}
}
