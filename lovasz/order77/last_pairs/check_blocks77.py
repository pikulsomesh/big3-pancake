# Theorem M, blocks that do not contain Y*. All numbers are counted in triples (one unit = m = 7 triples), multiplied by 4 for the charge kappa = 1/4.
# Part Y of size k: q, l, e, t = sum of t_Q over its big blocks, df = number of dropped triples; m*k = 2q+3e+l+t+df.
# real f = m(k-2)+l-q ; charged f' = f - q/4.  Every pair of points is in at most one triple: q+3e <= k(k-1)/2.
from fractions import Fraction as Fr
m=7;K=Fr(1,4);worst={}
pos=lambda x:max(x,0)
def note(n,x):worst[n]=min(worst.get(n,99),x)
def share(k,t,q):return pos(m-max(0,2*m-t,2*m-(m*k-q-t)))   # k >= 3: what a block with j = 1, n even needs; (Z) C >= 2m-t, (W) C >= 2m-F, F+t+w <= mk-q
# 1. shares add up to at most f'
for k in range(3,40):
    qm=min(k*(k-1)//2,m*k//2)
    for q in range(qm+1):
        for e in ((0,1) if k==3 and q==0 else (0,)):  # e>0 only lowers t; for k=3 a triple inside uses all three pairs, so q=0
            T=m*k-2*q-3*e
            if T<0:continue
            best=[0]*(T+1)
            for t in range(1,T+1):best[t]=max([best[t-1]]+[best[t-s]+share(k,s,q) for s in range(1,t+1)])
            for t in range(T+1):
                fp=m*(k-2)+0-q-K*q                    # l = 0 is the worst case (l only raises f' and lowers t)
                note(f'shares, k={min(k,6)}'+('+' if k>=6 else ''),fp-best[t])
# k >= 40: share <= t/2, 2q <= mk-t, so f' - t/2 >= m(k-2) - 5q/4 - t/2 >= mk/2 - 2m - q/4 >= 3mk/8 - 2m > 0
# 2. blocks. pair: burden = max(0, q-l+q/4)/beta, beta = 1 if t' = 0 else 2
def pairs():
    for q in(0,1):
        for df in range(3):
            for l in range(2*m-2*q-df+1):
                for t in range(2*m-2*q-l-df+1):
                    o=2*m-2*q-l-df-t                  # t in other big blocks
                    yield q,l,df,t,(pos(q-l+K*q)/(1 if o==0 else 2)),q+l+t+o   # last: F + t_Q + w
P2=sorted({(q,df,t,b,s) for q,l,df,t,b,s in pairs()})
def big(k):                                           # size k >= 3; for k >= 6 F is not bounded below 2m by (4) for the t that matter, so k = 6 stands for all larger k
    for q in range(min(k*(k-1)//2,m*k//2)+1):
        for t in range(m*k-2*q+1):yield q,t,share(k,t,q),m*k-q
B3=sorted(set(big(3)));B4=sorted({x for k in(4,5,6,7,8,9) for x in big(k)})
for q,df,t,b,s in P2:                                 # one pair
    note('j=1, n odd, pair',max(0,2*m-(s-t))-b)       # (W): C >= 2m - F
    note('j=1, n even, pair',max(0,2*m-t,2*m-(s-t))-b-m)
for BB,nm in((B3,'3'),(B4,'4+')):
    for q,t,sh,s in BB:
        assert sh>=0
        note('j=1, n even, size '+nm,max(0,2*m-t,2*m-(s-t))+sh-m)
def two(A,B):                                         # (q,t,share,s)
    for q1,t1,s1,S1 in A:
        for q2,t2,s2,S2 in B:
            if s1+s2>=0:continue
            C=max(0,2*m-t1-t2,2*m-(S1-t1)-(S2-t2),2*m-(S1-t1)-t2,2*m-(S2-t2)-t1)   # (Z2),(W),(ZY) twice
            yield C+s1+s2
PP=sorted({(q,t,-b,s) for q,df,t,b,s in P2})
for BB,nm in((PP,'pair'),(B3,'3'),(B4,'4+')):note('j=2, n even, pair and '+nm,min(two(PP,BB)))
note('j=2, n odd / j=3: two or three burdens <= m',m-2*Fr(5,4))
for n,x in worst.items():print(n,'least surplus',x);assert x>=0,n
