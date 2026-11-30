import pickle,re
D=set()
for l in open('consts.txt',encoding='utf-8'):
    for c in l.strip().split('.'):
        D.add(c.strip('«»'))
for l in open('tokens.txt',encoding='utf-8'):
    t=l.rstrip('\n'); D.add(t)
    for m in re.findall(r'[A-Za-z_][A-Za-z0-9_\'!?]*',t): D.add(m)
pickle.dump(D,open('dset.pkl','wb')); print(len(D))
