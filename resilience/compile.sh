#!/usr/bin/env bash
# Run inside lake env from replay.sh. Use only the supplied standalone modules.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in Edits EditGoal EditNumbers Resilience Negative
do
  cp "$here/$module.lean" .
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  echo "Checked $module"
done
lean -DwarningAsError=true --stdin < "$here/Types.lean" | tee types.txt
grep -Fq 'depends on axioms: [propext, Classical.choice, Quot.sound]' types.txt
leanexport Negative -- Quot Quot.mk Quot.lift Quot.ind BinaryRamsey.Paper.resilience \
  propext Quot.sound Classical.choice > negative.ndjson
leanexport Resilience -- \
  Quot Quot.mk Quot.lift Quot.ind BinaryRamsey.Paper.resilience \
  propext Quot.sound Classical.choice \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char \
  optParam autoParam semiOutParam outParam > resilience.ndjson
sha256sum resilience.ndjson
wc -lc resilience.ndjson
python3 -I -B -S "$here/audit.py" resilience.ndjson
