#!/bin/bash
S=/tmp/claude-0/-home-user-open-math-agents/57c07a82-b6f0-5c9d-85ac-efc7b44ad4a3/scratchpad
cp "$1" $S/lintroot/proofs/Erdos704.erdos_704.variants.davies_lower.lean && cd $S/lintroot && python3 -I tools/lint.py proofs/Erdos704.erdos_704.variants.davies_lower.lean data/catalog.json | python3 -c 'import json,sys;d=json.load(sys.stdin);print(d["ok"],d["errors"])'
