# usage: finish.sh <id> : writes elab.txt (elaboration + lint), source_row.txt, sha
id=$1; D=cloud-runs/formalize/mo-$id; f=$D/mo-$id.lean
{ echo "\$ cd /opt/lean/fc && lake env lean $f   ($(date -u +%FT%TZ), Lean $(cat /opt/lean/fc/lean-toolchain), formal-conjectures $(git -C /opt/lean/fc rev-parse --short HEAD 2>/dev/null))"; (cd /opt/lean/fc && PATH=$PATH:~/.elan/bin lake env lean /home/user/open-math-agents/$f 2>&1); echo "exit: $?"; echo; echo "\$ python3 -I tools/lint.py statements/mo-$id.lean data/catalog.json   (file copied there temporarily)"; bash /tmp/claude-0/s/dolint.sh $id; } > $D/elab.txt
python3 /tmp/claude-0/s/show.py $id > $D/source_row.txt
{ echo "\$ curl raw .../statements/mo-$id.lean -> $(bash /tmp/claude-0/s/raw.sh $id)  ($(date -u +%FT%TZ))"; echo "\$ GitHub search repo:lefttosolve2/open-math-agents is:pr \"mo-$id\" in:title, titles matching mo-$id:"; bash /tmp/claude-0/s/taken2.sh $id; } > $D/taken.txt
cat $D/elab.txt $D/taken.txt; sha256sum $f
