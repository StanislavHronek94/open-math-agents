#!/bin/bash
cd /tmp/claude-0/-home-user-open-math-agents/57c07a82-b6f0-5c9d-85ac-efc7b44ad4a3/scratchpad
in=$1; out=$2; bl=$out.blocked.json; echo '[]' > $bl
for it in 1 2 3 4 5 6; do
  python3 tools/untype.py $in $out $bl
  r=$(./tools/build.sh $out 0 | head -1); echo "iter $it $r"
  case "$r" in *errors=0*) echo DONE; exit 0;; esac
  python3 - $out $bl <<'PY'
import re,sys,json
out,bl=sys.argv[1],sys.argv[2]
L=open(out,encoding='utf-8').read().split('\n')
starts=[];cur=0
for i,l in enumerate(L):
    if l and not l[0].isspace(): cur=i
    starts.append(cur)
b=set(json.load(open(bl)))
log=open(out[:-5]+'.log',encoding='utf-8').read()
new=set()
for m in re.finditer(re.escape(out.split('/')[-1])+r':(\d+):\d+: error',log):
    new.add(starts[int(m.group(1))-1])
b|=new; json.dump(sorted(b),open(bl,'w')); print('blocked',len(b),'new',len(new))
PY
done
