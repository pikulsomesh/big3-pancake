from fractions import Fraction as F
import check_class as mix
mul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
det=lambda A:A[0][0]*A[1][1]-A[0][1]*A[1][0]
tr=lambda A:A[0][0]+A[1][1]
a=[[F(1,2),F(3,4)],[1,F(-1,2)]];b=[[1,0],[0,-1]];c=[[5,-12],[2,-5]];N=[[0,6],[1,0]]
print('det',det(a),det(b),det(c),'tr ab',tr(mul(a,b)),'det ab',det(mul(a,b)))
print('disc bc',tr(mul(b,c))**2-4*det(mul(b,c)),'disc ac',tr(mul(a,c))**2-4*det(mul(a,c)))
x=mul(N,a);y=mul(a,N);t=[[x[i][j]-y[i][j] for j in range(2)] for i in range(2)]
print('t',t,'det t',det(t),'tr(N aNa)',tr(mul(N,mul(a,mul(N,a)))),'aNa',mul(a,mul(N,a)))
print('t commutes with a up to sign',[[mul(t,a)[i][j]+mul(a,t)[i][j] for j in range(2)] for i in range(2)],'and N',[[mul(t,N)[i][j]+mul(N,t)[i][j] for j in range(2)] for i in range(2)])
n=0
for p in range(11,20000):
    if mix.isp(p) and p!=23 and p%4==3:
        chi=lambda x:pow(x%p,(p-1)//2,p)==1
        if chi(6) and chi(105) and not chi(345) and p<6000: mix.run(p,False);n+=1
print('class primes below 6000 with (H), l and m odd all confirmed:',n)
