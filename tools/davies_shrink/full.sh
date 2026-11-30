#!/bin/bash
# full.sh SRC_DIR OUT  -- full pipeline; prints final size; does not build
set -e
cd /tmp/claude-0/-home-user-open-math-agents/57c07a82-b6f0-5c9d-85ac-efc7b44ad4a3/scratchpad
src=$1; o=$2
python3 tools/combine.py $src $o.comb.lean
python3 tools/strip.py $o.comb.lean $o.strip.lean >/dev/null
./tools/dcfix.sh $o.strip.lean $o.dc.lean >/dev/null
python3 tools/minify.py $o.dc.lean $o.a.lean --lemma --rename --kw --join >/dev/null
python3 - $o.a.lean $o.b.lean <<'PY'
import re,sys
s=open(sys.argv[1],encoding='utf-8').read()
cands='ϱϰϖϕϑςϵϒϏϐ'
nm=next(c for c in cands if c not in s)
out=[];done=False
for l in s.split('\n'):
    if not done and not l.startswith('import'): out.append('abbrev '+nm+':=ℝ'); done=True
    if l.startswith('import') or 'OMA.solution' in l: out.append(l); continue
    out.append(re.sub(r'ℝ(?![≥≤0-9])', nm, l))
open(sys.argv[2],'w',encoding='utf-8').write('\n'.join(out))
print(nm)
PY
python3 tools/thmalias.py $o.b.lean $o.c.lean 1 >/dev/null
python3 tools/typealias.py $o.c.lean $o.d.lean EuclideanSpace,UnitAddCircle,Matrix.unitaryGroup,ZMod,Finset,Matrix,Equiv.Perm,Quaternion,UnitAddTorus >/dev/null
python3 tools/typealias.py $o.d.lean $o.e.lean Real.pi,Continuous,Function.Injective,HasDerivAt,Summable,ContinuousOn,Set.Icc,Set.Ioc,ENNReal.ofReal,Complex.I >/dev/null
python3 tools/typealias.py $o.e.lean $o.f.lean Matrix.toEuclideanCLM,ZMod.stdAddChar,MeasurableSpace,finSumFinEquiv,DecidableEq,CompactSpace,ZMod.chineseRemainder,EuclideanSpace.single,TopologicalSpace,BorelSpace,SecondCountableTopology,starRingEnd,Fintype.equivFin >/dev/null
python3 tools/thmalias.py $o.f.lean $o.g.lean 1 >/dev/null
python3 tools/hoist.py $o.g.lean $o.h.lean >/dev/null
SW=$(python3 - $o.h.lean <<'PY'
import re,sys
s=open(sys.argv[1],encoding='utf-8').read()
def f(t):
    m=re.search(r'^abbrev (\S+):='+re.escape(t)+'$',s,re.M); return m.group(1)
print('Y:%s,O:%s,V:%s'%(f('ℝ'),f('@ZMod'),f('@Real.pi')))
PY
)
python3 tools/swap.py $o.h.lean $o.lean "$SW" >/dev/null
./tools/lint.sh $o.lean || true
wc -c < $o.lean
