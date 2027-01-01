"""Writes lean/PancakeBounds/ShortBlocksData*.lean: for every block of at most 7 pancakes a few copies of it and a list of flips that sorts them.

usage: python3 gen_short_blocks.py OUTDIR    (a few minutes on 4 cores; the lists are checked again in Lean)
"""
import sys,subprocess,os,tempfile
here=os.path.dirname(os.path.abspath(__file__));out=os.path.abspath(sys.argv[1]);os.chdir(tempfile.mkdtemp())
subprocess.run(['g++','-O2','-o','search',here+'/short_blocks_search.cpp'],check=True)
go=lambda *a: subprocess.Popen(['./search']+[str(x) for x in a])
def wait(ps):
    for p in ps: assert p.wait()==0
wait([go(2,14,0,1,31,'c2.txt'),go(3,10,0,1,33,'c3.txt'),go(4,7,0,1,31,'c4.txt'),go(5,6,0,1,33,'c5.txt')]);wait([go(6,5,0,1,33,'c6.txt')])
wait([go(7,4,i,4,31,f'c7_{i}.txt') for i in range(4)])
def perms(n):
    if n==0: return [[]]
    return [s[:i]+[n-1]+s[i:] for s in perms(n-1) for i in range(n)]
def flips(ks,s):
    for k in ks: s=s[:k][::-1]+s[k:]
    return s
K={1:16,2:14,3:10,4:7,5:6,6:5}
rd=lambda f:[l.strip() for l in open(f)]
pl=lambda l:[int(x) for x in l.split(',')] if l else []
D={1:[(16,[])]}
for n in range(2,7): D[n]=[(K[n],pl(l)) for l in rd(f'c{n}.txt')]
L=[l for i in range(4) for l in rd(f'c7_{i}.txt')];P=perms(7);bad=[''.join(map(str,P[i])) for i,l in enumerate(L) if l=='x'];open('bad7.txt','w').write('\n'.join(bad)+'\n')
wait([go(7,5,i,4,39,f'd_{i}.txt','bad7.txt') for i in range(4)])
ex=[l for i in range(4) for l in rd(f'd_{i}.txt')]
E={b:pl(x) for b,x in zip(bad,ex)}
D[7]=[(5,E[''.join(map(str,s))]) if l=='x' else (4,pl(l)) for s,l in zip(P,L)]
for n in D:
    for s,(k,ks) in zip(perms(n),D[n]):
        N=k*n;assert flips(ks,[i*n+x for i in range(k) for x in s])==list(range(N)) and 4*(len(ks)+4)<=5*N and N<=36
    assert len(perms(n))==len(D[n])
def w(name,es):
    s=f'def {name} : List (ℕ × List ℕ) := [\n';line='  '
    for i,(k,ks) in enumerate(es):
        x=f'({k},[{",".join(map(str,ks))}])'+(',' if i<len(es)-1 else ']')
        if len(line)+len(x)>116: s+=line+'\n';line='  '
        line+=x
    return s+line+'\n'
hd=lambda t:f'import PancakeBounds.ShortBlocks\n\n/-!\n# Short blocks: flip lists {t}\n\nWritten by `gen_short_blocks.py`. One entry for each block, in the order of `perms`: a number of copies and flips that sort them.\nThe kernel checks them here.\n-/\n\nnamespace Pancake.Rate\n\n'
s=hd('for up to 6 pancakes')
for n in range(1,6): s+=w(f'short{n}',D[n])
for i in range(4): s+=w(f'short6{"abcd"[i]}',D[6][180*i:180*i+180])
s+='def short6 : List (ℕ × List ℕ) := short6a ++ short6b ++ short6c ++ short6d\n'
for n in range(1,7): s+=f'theorem short{n}_ok : chk {n} (perms {n}) short{n} = true := by decide +kernel\n'
open(out+'/ShortBlocksData.lean','w').write(s+'end Pancake.Rate\n')
for q in range(4):
    s=hd(f'for 7 pancakes, part {q+1} of 4')
    for i in range(6*q,6*q+6):
        s+=w(f'seven{i}',D[7][210*i:210*i+210])
        s+=f'theorem seven{i}_ok : chk 7 (part {i}) seven{i} = true := by decide +kernel\n'
    open(out+f'/ShortBlocksData{q+1}.lean','w').write(s+'end Pancake.Rate\n')
