#!/bin/bash
# pipe.sh SRC_DIR OUTNAME [minify flags...]
set -e
cd /tmp/claude-0/-home-user-open-math-agents/57c07a82-b6f0-5c9d-85ac-efc7b44ad4a3/scratchpad
src=$1; out=$2; shift 2
python3 tools/combine.py $src $out.comb.lean
python3 tools/strip.py $out.comb.lean $out.strip.lean >/dev/null
./tools/dcfix.sh $out.strip.lean $out.dc.lean
python3 tools/minify.py $out.dc.lean $out.lean "$@"
./tools/lint.sh $out.lean || true
