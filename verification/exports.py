"""Read the NDJSON name/constant tables, independently of the replay log.

This checks *which* constants were exported. It is not a type or proof checker.
The L054 command's trusted inputs are produced by leanexport version 3.1.0.
No export or Lean input is executed here.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
KINDS = {"types": "ind", "ctors": "ctor", "recs": "rec"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VERSION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def parse(path):
    # Stream past expressions. Follow the name DAG with component boundaries
    # intact, including numeric indices on private declarations.
    names = {0: ()}
    decls = {}
    h = sha256()
    meta = 0
    count = 0
    with path.open("rb") as f:
        for count, line in enumerate(f, 1):
            h.update(line)
            if line.startswith((b'{"ie":', b'{"app":', b'{"bvar":', b'{"const":',
                                b'{"forallE":', b'{"il":', b'{"imax":', b'{"max":')):
                continue
            rec = json.loads(line)
            if "meta" in rec:
                require(rec["meta"]["lean"]["githash"] == VERSION, "toolchain")
                require(rec["meta"]["format"]["version"] == "3.1.0", "format")
                meta += 1
            elif "in" in rec:
                n = rec["in"]
                numeric = "num" in rec
                val = rec["num" if numeric else "str"]
                part = val["i" if numeric else "str"]
                require(n not in names and type(part) is (int if numeric else str), "bad name")
                names[n] = names[val["pre"]] + (part,)
            elif "ie" in rec or "il" in rec:
                continue
            else:
                require(len(rec) == 1, "unexpected record")
                kind, body = next(iter(rec.items()))
                if kind == "inductive":
                    rows = [(v, tag) for key, tag in KINDS.items() for v in body[key]]
                else:
                    require(kind in {"def", "thm", "axiom", "opaque", "quot"}, kind)
                    rows = [(body, kind)]
                for val, tag in rows:
                    name = names[val["name"]]
                    require(name not in decls, f"multiple declarations {name}")
                    require(not val.get("isUnsafe") and val.get("safety", "safe") == "safe",
                            f"unsafe definition {name}")
                    decls[name] = tag
    require(meta == 1, "metadata count")
    print(f"{h.hexdigest()} {count} rows, {len(decls)} declared names.")
    return decls


def decode(n):
    require(re.fullmatch(r"[\w'.]+", n), "unsupported local name")
    return tuple(int(s) if s.isdigit() else s for s in n.split("."))


def check(decls, requested):
    require({n for n, k in decls.items() if k == "axiom"} == {decode(n) for n in AXIOMS},
            "unexpected axiom set")
    for n, k in requested.items():
        require(n in decls and k == decls[n], f"missing or different kind {n}")


def expect_fail(decls, req, token):
    try:
        check(decls, req)
    except ValueError as exc:
        require(token in str(exc), f"wrong failure: {exc}")
    else:
        raise ValueError("bad export accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--selected", action="store_true",
                        help="test the narrower 356-name export instead")
    args = parser.parse_args()
    rows = [s.split("\t") for s in (HERE / "inventory.tsv").read_text().splitlines()]
    local = {decode(r[1]): r[5] for r in rows if r[0] == "D"}
    names = {decode(r[1]) for r in rows if r[0] == "T"}
    require(len(names) == 356 and len(local) == 1323, "scope")
    req = {n: local[n] for n in names} if args.selected else local
    decls = parse(args.export)
    check(decls, req)
    print("No partial or unsafe definition in the export.")
    present = set(decls) & set(local)
    print(f"Present: all {len(req)} requested, {len(present)} local names of 1323.")
    print("Local kinds:", sorted(Counter(decls[n] for n in present).items()))
    print("Axioms:", sorted(AXIOMS))
    # Alter decoded dictionaries, never the source export.
    name = decode("BinaryRamsey.Paper.finite")
    without = dict(decls)
    del without[name]
    expect_fail(without, req, "missing or different kind")
    expect_fail({**decls, name: "def"}, req, "missing or different kind")
    expect_fail({**decls, ("unapproved",): "axiom"}, req, "unexpected axiom set")
    print("Rejected dropped theorem, different kind and added axiom.")


if __name__ == "__main__":
    main()
