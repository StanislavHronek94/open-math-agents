#!/bin/bash
# replicate tools/check.sh compile step: guard + #print axioms
S=/tmp/claude-0/-home-user-open-math-agents/57c07a82-b6f0-5c9d-85ac-efc7b44ad4a3/scratchpad
f=$1; base=$(basename ${f%.lean})
{ cat $f; printf '\n%s\n#print axioms %s\n' "example : type_of% @_root_.Erdos704.erdos_704.variants.davies_lower := _root_.OMA.solution" "OMA.solution"; } > $S/OMASubmission_$base.lean
cd /opt/lean/fc && export PATH=$HOME/.elan/bin:$PATH
start=$(date +%s)
timeout 1800 lake env lean $S/OMASubmission_$base.lean > $S/check_$base.log 2>&1; rc=$?
echo "rc=$rc time=$(( $(date +%s)-start ))s errors=$(grep -cE '(^|:)[0-9]+:[0-9]+: error' $S/check_$base.log)"
grep -A3 "depends on axioms\|does not depend" $S/check_$base.log
