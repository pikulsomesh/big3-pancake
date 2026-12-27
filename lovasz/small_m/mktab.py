import smallm,attach
with open('attach.txt','w') as f:
    for L in range(5,15):
        A=attach.run(L); print(L,*[A[k] for k in ('kC','kM','kT','rC','rM','rT')],file=f)
    print(0,file=f); print(*smallm.ex[:80],file=f)
