#!/usr/bin/env bash
# Prerequisite: build the main proof via verification/replay.sh build.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
cd "$here/.."
sha256sum --quiet -c verification/formal.sha256
mkdir -p .cache
out=$(mktemp -d "$PWD/.cache/edit-replay-XXXXXXXX")
echo "Replay directory $out"
cd formal
lake env bash "$here/compile.sh" "$out"
rc=0
lake comparator --config "$here/negative.json" --challenge-from-export "$out/resilience.ndjson" \
  --solution-from-export "$out/negative.ndjson" > "$out/negative.txt" 2>&1 || rc=$?
cat "$out/negative.txt"
test "$rc" -eq 1
grep -Fxq "error: Challenge and solution theorem statement do not match: 'BinaryRamsey.Paper.resilience'" "$out/negative.txt"
echo 'Rejected an additional hypothesis.'
lake check --from-export "$out/resilience.ndjson" --paranoid
cd ..
sha256sum --quiet -c verification/formal.sha256
echo 'Resilience replay passed.'
