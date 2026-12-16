#!/usr/bin/env bash
# Run from a trusted unpacked copy. See REPRODUCE.md for prerequisites.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
v="$root/verification"
sha256sum --quiet -c "$v/formal.sha256"
mkdir -p "$root/.cache"
out=$(mktemp -d "$root/.cache/replay-XXXXXXXX")
printf 'Replay directory %s\n' "$out"
cd formal
lake --version
lean --version

ramsey_build() {
  lake build Ramsey +Ramsey.Paper.Audit +Ramsey.Paper.Reference +Ramsey.Paper.Negative
}
ramsey_inspect() {
  lake env lean --stdin <"$v/Types.lean" >"$out/types.txt"
  cmp "$v/types.txt" "$out/types.txt"
  cat "$out/types.txt"
  lake env lean --stdin <"$v/Inventory.lean" >"$out/inventory.tsv"
  cmp "$v/inventory.tsv" "$out/inventory.tsv"
  sha256sum "$out/inventory.tsv"
  lake env lean --stdin <"$v/Signatures.lean" >"$out/signatures.jsonl"
  cmp "$v/signatures.jsonl" "$out/signatures.jsonl"
  sha256sum "$out/signatures.jsonl"
}

ramsey_export() {
  local mode="$1" n
  local -a names opts=()
  case "$mode" in
    selected)
      mapfile -t names < <(sed -n 's/^#print axioms //p' Ramsey/Paper/Audit.lean)
      opts=(--selected)
      n=356 ;;
    all-names)
      mapfile -t names < <(awk -F'\t' '$1=="D" {print $2}' "$out/inventory.tsv")
      n=1323 ;;
    *) return 2 ;;
  esac
  test "${#names[@]}" -eq "$n"
  printf 'Requested %d distinct local names (%s)\n' "$n" "$mode"
  local dest="$out/$mode.ndjson"
  lake env leanexport Ramsey -- \
    Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
    Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char \
    optParam autoParam semiOutParam outParam >"$dest"
  sha256sum "$dest"
  wc -lc "$dest"
  python3 -I -B -S "$v/exports.py" "$dest" "${opts[@]}"
  lake check --from-export "$dest" --paranoid
}

ramsey_compare() {
  lake comparator --config ramsey-comparator.json --paranoid
  local rc=0
  lake comparator --config ramsey-negative.json >"$out/negative.txt" 2>&1 || rc=$?
  cat "$out/negative.txt"
  test "$rc" -eq 1
  grep -Fxq "error: Challenge and solution theorem statement do not match: 'BinaryRamsey.Paper.finite'" "$out/negative.txt"
  echo "Expected rejection of the added hypothesis."
}

case "${1:-build}" in
  build)     ramsey_build ;;
  inspect)   ramsey_inspect ;;
  default)   lake check ;;
  selected)  ramsey_inspect; ramsey_export selected ;;
  all-names) ramsey_inspect; ramsey_export all-names ;;
  compare)   ramsey_compare ;;
  all)       ramsey_build
             ramsey_inspect
             ramsey_compare
             ramsey_export selected
             ramsey_export all-names
             lake check ;;
  *) echo "Choose build, inspect, default, selected, all-names, compare, or all" >&2; exit 2 ;;
esac
cd "$root"
sha256sum --quiet -c "$v/formal.sha256"
echo "Completed ${1:-build}."
