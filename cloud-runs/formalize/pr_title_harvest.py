import subprocess,json,time,re,datetime as D,sys
ids=set()
def q(lo,hi,page=1):
    qs=f'repo:lefttosolve2/open-math-agents is:pr mo in:title created:{lo}..{hi}'
    for t in range(4):
        r=subprocess.run(['gh','api','-X','GET','search/issues','-f',f'q={qs}','-f','per_page=100','-f',f'page={page}'],capture_output=True,text=True)
        time.sleep(2.1)
        if r.returncode==0: return json.loads(r.stdout)
        time.sleep(20)
    raise Exception(r.stderr)
def fmt(t): return t.strftime('%Y-%m-%dT%H:%M:%SZ')
def run(lo,hi):
    d=q(fmt(lo),fmt(hi))
    n=d['total_count']
    if n>1000:
        mid=lo+(hi-lo)/2; run(lo,mid); run(mid+D.timedelta(seconds=1),hi); return
    items=d['items']; p=1
    while len(items)<n and p<10:
        p+=1; items+=q(fmt(lo),fmt(hi),p)['items']
    for it in items:
        for m in re.findall(r'mo-(\d+)',it['title']): ids.add(int(m))
    print(fmt(lo),fmt(hi),n,len(ids),file=sys.stderr,flush=True)
run(D.datetime(2025,1,1),D.datetime(2026,12,1))
json.dump(sorted(ids),open(sys.argv[1],'w'))
