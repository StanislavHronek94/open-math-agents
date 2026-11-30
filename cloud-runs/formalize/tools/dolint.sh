# usage: dolint.sh <id>   (copies to statements/ temporarily, runs lint, removes)
id=$1; f=cloud-runs/formalize/mo-$id/mo-$id.lean
cp $f statements/mo-$id.lean && python3 -I tools/lint.py statements/mo-$id.lean data/catalog.json; echo "lint exit: $?"; rm -f statements/mo-$id.lean
