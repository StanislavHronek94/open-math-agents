#!/bin/bash
# iterate deadcode until no removed decl's last name component is mentioned in output
in=$1; out=$2; keep=$out.keep; : > $keep
for i in 1 2 3 4 5 6; do
  python3 tools/deadcode.py $in unreached.txt $out $keep >/dev/null
  python3 - "$out" "$keep" <<'PY'
import re,sys
out,keep=sys.argv[1],sys.argv[2]
t=open(out,encoding='utf-8').read()
toks=set(re.findall(r"[\w'.₀-₉ₐ-ₜ]+",t))
last=set()
for x in toks:
    last.update(x.split('.'))
add=[]
for l in open(out+'.removed',encoding='utf-8'):
    nm=l.split()[1]; sh=nm.split('.')[-1]
    if sh in last: add.append(nm)
open(keep,'a').write(''.join(a+'\n' for a in add))
print(len(add))
sys.exit(0 if add else 3)
PY
  [ $? -eq 3 ] && break
done
python3 tools/deadcode.py $in unreached.txt $out $keep
