#!/bin/bash
# usage: build.sh file.lean  -> writes file.log, prints errors summary
f=$1; S=$(cd $(dirname $f); pwd)/$(basename $f)
cd /opt/lean/fc && export PATH=$HOME/.elan/bin:$PATH
start=$(date +%s)
lake env lean -j4 "$S" > "${S%.lean}.log" 2>&1; rc=$?
end=$(date +%s)
echo "rc=$rc time=$((end-start))s errors=$(grep -c ': error' ${S%.lean}.log)"
grep -A3 ': error' "${S%.lean}.log" | head -${2:-60}
