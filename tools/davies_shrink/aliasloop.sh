#!/bin/bash
# aliasloop.sh in.lean out.lean cand1,cand2,...
cd /tmp/claude-0/-home-user-open-math-agents/57c07a82-b6f0-5c9d-85ac-efc7b44ad4a3/scratchpad
in=$1; out=$2; c=$3
for it in 1 2 3 4; do
  python3 tools/typealias.py $in $out "$c" > /dev/null
  r=$(./tools/build.sh $out 0 | head -1); echo "iter $it: $r ($(wc -c < $out) bytes)"
  case "$r" in *errors=0*) echo "OK $c"; exit 0;; esac
  c=$(python3 - "$out" "$c" <<'PY'
import re,sys
out,c=sys.argv[1],sys.argv[2].split(',')
L=open(out,encoding='utf-8').read().split('\n')
log=open(out[:-5]+'.log',encoding='utf-8').read()
alias={}
for l in L:
    m=re.match(r'abbrev (\S+):=@(\S+)$',l)
    if m: alias[m.group(1)]=m.group(2)
bad=set()
for m in re.finditer(r':(\d+):\d+: error',log):
    n=int(m.group(1))
    for k in range(max(0,n-3),min(len(L),n+1)):
        for a,t in alias.items():
            if t in c and re.search(r'(?<![\w.])'+re.escape(a)+r'(?![\w])',L[k]): bad.add(t)
        mm=re.search(r'@(\S+)$',L[k])
    if n<=len(alias)+20:
        mm=re.match(r'abbrev \S+:=@(\S+)',L[n-1])
        if mm: bad.add(mm.group(1))
print(','.join(x for x in c if x not in bad))
sys.stderr.write('dropped '+','.join(sorted(bad))+'\n')
PY
)
done
echo "FAILED"; exit 1
