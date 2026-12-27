# make2.py: writes the input files of EXCEPTIONS.md (run in the folder order77)
import sys;sys.path.insert(0,'.')
from make import red,com,sw,rl,rels
t='abac';pw=lambda w,i:w*i if i>=0 else w[::-1]*-i
put=lambda f,L:open('exceptions/in/'+f+'.in','w').write(''.join(x+'\n' for x in L))
EX=[tuple(x.split()) for x in open('in/exceptions.txt')];s6='bacacabacaca';w=red('abacac'*2)
r='abcbabcbcbabcbcbcbabcbcb'
S=[x.strip() for k in(3,4) for x in open(f'lists/T{k}.txt')]
put('six_T',[f'{x}|{s6};{x}' for x in S])
put('six_T2',[f'{x.strip()}|{s6};{x.strip()}' for x in open('lists/T2.txt')])
al=['abcabcbcbcbcbcbcabcabcbcbcbcbcbc','abcbcbcbcbabcbcbcbcbcbcbabcbcbcbcbabcbcbcbcbcbcb']
W=sw(w);nor=[red(g+W+g+z) for g,z in(('a',W),('b',W),('c',W))];nop=[red(g+W+g+W[::-1]) for g in 'abc']
P=[f"six|{s6}|{';'.join(al)};abcbabcacabacaba"]
P+=[f"E1|abcbabcbabacabac|{red('abacabac'+'ab'+'cabacaba'+'ba')};{t*14}"]
P+=[f"E2|{r}|{';'.join(nop)}",f"r from six exchanged|{W}|{r}"]
for i in(2,7,13):
    p,q=EX[i];a,b=(p,q) if q=='abcbabca' else (q,p)
    P.append(f"{a} & 2:{b}|{';'.join(rels([a,sw(b)]))}|{';'.join(nor)}")
put('prove',P)
p5=EX[4][0]
put('triples',[f"{EX[9][0]} + bcbcbcacabcbcbcb & 2:{EX[9][1]}|{';'.join(rels([EX[9][0],'bcbcbcacabcbcbcb',sw(EX[9][1])]))}",f"{EX[8][0]} + bcbcbcacabcbcbcb & 2:{EX[8][1]}|{';'.join(rels([EX[8][0],'bcbcbcacabcbcbcb',sw(EX[8][1])]))}"])
