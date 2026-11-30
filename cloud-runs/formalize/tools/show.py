import gzip,json,sys
d=json.load(gzip.open('data/extra3.json.gz','rt'))
R={r[0]:r for r in d['rows']}
for i in sys.argv[1:]:
    r=R.get(int(i))
    if not r: print(i,'MISSING');continue
    print('=====',r[0],'|',r[1],'|',r[3],'| score',r[4],'| ans',r[6],'|',r[7],'|',r[8],'| len',len(r[9]))
    print(r[9]);print()
