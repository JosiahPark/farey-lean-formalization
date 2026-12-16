#!/usr/bin/env bash
set -euo pipefail
if grep -Enw 'sorry|admit|axiom' Farey.lean Farey/*.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo 'import Farey' > "$tmp/Audit.lean"
awk '/^theorem / {print "#print axioms Farey." $2}' Farey/*.lean >> "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/report"
python3 - "$tmp" <<'PY'
import pathlib,sys,re
p=pathlib.Path(sys.argv[1])
report=(p/'report').read_text()
names=re.findall(r'#print axioms (\S+)',(p/'Audit.lean').read_text())
if not names: raise SystemExit('No theorems found')
for name in names:
    m=re.search(re.escape("'"+name+"'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", report)
    if not m: raise SystemExit('Missing audit for '+name)
    if m[1] and set(map(str.strip,m[1].split(',')))-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('Unexpected dependency for '+name)
PY
