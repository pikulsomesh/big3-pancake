import glob,re,collections
C=collections.Counter()
for f in glob.glob('*.txt'):
    for L in open(f):
        if not L.startswith('R='):continue
        z=dict(re.findall(r'(\w+)=(-?\d+)',L));z={k:int(x) for k,x in z.items()}
        r=z['l']/z['d'];cl='<=1/2' if r<=.5 else '<2/3' if r<2/3 else '<1' if r<1 else '=1' if r==1 else '>1'
        C[z['eta'],z['f'] if z['f']<3 else 3,cl,z['J']]+=1
for k in sorted(C):print(k,C[k])
