#!/usr/bin/env bash
set -euo pipefail
if grep -Enw 'sorry|admit|axiom' Farey.lean Farey/*.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo 'import Farey' > "$tmp/Audit.lean"
awk '/^theorem / {print "#print axioms Farey." $2}' Farey/*.lean >> "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/report"
python3 tools/build_roadmap.py "$tmp/report"
