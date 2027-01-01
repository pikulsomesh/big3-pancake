import wr, threading, time, pickle, sys, os
from wr2 import merge
i=int(sys.argv[1]); P=f'm/LC{i}.pkl'
if os.path.exists(P): wr.LC.update({k:v for k,v in pickle.load(open(P,'rb')).items() if v})
def sv():
    while 1:
        time.sleep(60); pickle.dump({k:v for k,v in list(wr.LC.items()) if v},open(P+'t','wb')); os.replace(P+'t',P); print(time.strftime('%H:%M'),len(wr.LC),sum(v is None for v in list(wr.LC.values())),m.dep if 'm' in globals() else '',len(m.out),flush=True)
t=time.time(); n=[n for k in(0,1) for a,n,q in pickle.load(open(f'td{k}.pkl','rb')) if a==i][0]
m=wr.Em(i,str(i)); threading.Thread(target=sv,daemon=True).start()
m.go(merge(i,n)); s=wr.wrap_(m.out); open(f'out2/R{i}.lean','w').write(s); print(i,len(s),len(m.out),time.time()-t,flush=True)
