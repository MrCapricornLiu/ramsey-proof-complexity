"""Offline consistency checks for the unpacked source release (Python 3.10+).

Read text and JSON only. A checksum identifies bytes, not an author. Use
verification/replay.sh for proof checking. Only the syntax used in this
release is recognized here.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
V = ROOT / "verification"
PAPER_PDF = "Polynomial Calculus and Resolution over Parities on Random Ramsey Formulas.pdf"
CORE = "20bd4fd94fb51e3bae85f656e3f4d61cfa522c7f63982c7927808017afdb3c71"
CATALOGUE = "cfd54fa6cbc183f682f4bd4e609b9800edcb6077c848d2da4fcb01e3659e4f13"
TYPES = "345fa7e86f794a7396a01e20660e6988c32cd4ebd13d83b2dde68e7800053491"
PAIRS = {
    "BinaryRamsey.finite_bound": "BinaryRamsey.FiniteGoal",
    "BinaryRamsey.ramsey_dag": "BinaryRamsey.Goal",
    "Ramsey.Scale.upper_solution": "Ramsey.Scale.UpperGoal",
    "Ramsey.Scale.degree_solution": "Ramsey.Scale.DegreeGoal",
    "Ramsey.Scale.prefix_solution": "Ramsey.Scale.PrefixGoal",
    "BinaryRamsey.Paper.finite": "BinaryRamsey.Paper.FiniteGoal",
    "BinaryRamsey.Paper.asymptotic": "BinaryRamsey.Paper.LimitGoal",
    "Ramsey.CNF.upper": "Ramsey.CNF.UpperGoal",
    "Ramsey.CNF.affine": "Ramsey.CNF.AffineGoal",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def manifest(path):
    entries = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        code, name = line.split("  ", 1)
        valid_name = name == PAPER_PDF or re.fullmatch(r"[a-zA-Z0-9_./-]+", name)
        need(name not in entries and valid_name, name)
        item = ROOT
        for part in name.split("/"):
            need(part not in {"", ".", ".."}, name)
            item = item / part
            need(not item.is_symlink(), "symlink " + name)
        need(item.is_file() and digest(item) == code, "hash mismatch " + name)
        entries[name] = code
    return entries


def paper(entries):
    names = {p for p in entries if p.startswith("paper/")}
    files = {}

    def visit(stem):
        key = "paper/" + stem + ".tex"
        need(key in names and key not in files, key)
        text = (ROOT / key).read_text(encoding="utf-8")
        files[key] = text
        for s in re.findall(r"\\input\{([a-z]+)\}", text):
            visit(s)
    visit("main")
    body = "\n".join(files.values())
    bib = "paper/references.bib"
    need(set(files) | {bib} == names and len(files) == 10, "paper file set")
    need(re.findall(r"\\bibliography\{([^}]+)\}", body) == ["references"], "bibliography")
    need(not re.search(r"\\(?:include|write18|openout)\b|\b(?:TODO|FIXME)\b", body), "source flag")
    keys = re.findall(r"^@\w+\{([^,]+),", (ROOT / bib).read_text(encoding="utf-8"), re.M)
    cites = [key.strip() for line in re.findall(r"\\cite(?:\[[^\]]+\])?\{([^}]+)\}", body)
             for key in line.split(",")]
    need(len(set(keys)) == len(keys) and set(keys) == set(cites), "citation keys")
    labels = re.findall(r"\\label\{([^}]+)\}", body)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", body)
    need(len(labels) == len(set(labels)) and set(refs) <= set(labels), "cross-references")
    envs = re.findall(r"\\begin\{(?:lemma|theorem|definition|proposition|corollary)\}"
                      r"(?:\[[^\]]*\])?\s*\\label\{([^}]+)\}", body)
    need(len(envs) == 24 and "eq:first" in labels, "numbered items")
    print(f"Paper: {len(files)} TeX files, {len(keys)} bibliography entries, "
          f"{len(labels)} labels, {len(refs)} references.")
    return set(envs) | {"eq:first"}


def closure(graph, seeds):
    reached, todo = set(), list(seeds)
    while todo:
        item = todo.pop()
        if item not in reached:
            reached.add(item)
            todo.extend(graph[item])
    return reached


def compiled(files):
    root = ROOT / "formal"
    need(digest(V / "inventory.tsv") == CATALOGUE and digest(V / "signatures.jsonl") == TYPES,
         "inventory or signature digest")
    imports = {}
    for path in sorted(files):
        if not path.endswith(".lean"):
            continue
        module = path[7:-5].replace("/", ".")
        source = (ROOT / path).read_text(encoding="utf-8")
        lines = re.findall(r"^(?:public )?import ([\w.]+)$", source, re.M)
        imports[module] = set(lines) - {"Mathlib"}
    active = closure(imports, ["Ramsey"])
    need(len(active) == 109 and set(imports) - active ==
         {"Ramsey.Paper." + name for name in ("Reference", "Negative", "Audit")}, "import scope")
    rows = [s.split("\t") for s in (V / "inventory.tsv").read_text(encoding="utf-8").splitlines()]
    info = {r[1]: r[2:] for r in rows if r[0] == "D"}
    need(len(info) == 1323 and {r[1] for r in rows if r[0] == "M"} == active, "local scope")
    need(Counter(v[3] for v in info.values()) ==
         {"thm": 992, "def": 296, "ctor": 17, "ind": 9, "rec": 9}, "declaration kinds")
    graph = {}
    for name, (module, lo, hi, _, flag, axs, deps) in info.items():
        need(module in active and flag == "false" and
             (axs == "-" or set(axs.split(",")) <= ALLOWED), name)
        graph[name] = [] if deps == "-" else deps.split(",")
        need(set(graph[name]) <= info.keys(), name)
    names = re.findall(r"^#print axioms (\S+)$",
                       (root / "Ramsey/Paper/Audit.lean").read_text(encoding="utf-8"), re.M)
    need(len(names) == len(set(names)) == 356 and set(names) ==
         {r[1] for r in rows if r[0] == "T"}, "audit scope")
    data = [json.loads(line) for line in (V / "signatures.jsonl").read_bytes().splitlines()]
    need([row[0] for row in data] == names, "type order")
    actual = (V / "types.txt").read_text(encoding="utf-8").splitlines()
    need(len(actual) == 11, "type pairs")
    for i, (name, goal) in enumerate(PAIRS.items()):
        parts = []
        for part in goal.split("."):
            parts = [parts, part]
        need([name, [], ["c", parts, []]] in data and info[name][3] == "thm"
             and info[goal][3] == "def" and info[name][0] != info[goal][0]
             and actual[i].split("\t") == [name, goal, info[name][0], info[goal][0]], name)
    need(len(closure(graph, names)) == 1127, "dependency closure")
    print("Lean records: 109 modules, 1323 local names, 356 audited types, 9 exact goal pairs.")
    return info


# A row may illustrate more than one assertion. The roots designate the
# statements for that row, independently of which helper names the map lists.
# Reachability in the compiled proof distinguishes an actual dependency from
# a similarly named lemma in a different argument. It cannot check semantics.
ROOTS = {
    "cor:edits": "BinaryRamsey.Paper.resilience",
    "thm:main": "BinaryRamsey.Paper.finite BinaryRamsey.Paper.asymptotic BinaryRamsey.ramsey_dag",
    "thm:block": "Ramsey.Scale.degree_solution",
    "def:affine": "BinaryRamsey.affineProof BinaryRamsey.reverse_simulation",
    "lem:upper": ("Ramsey.CNF.upper BinaryRamsey.Unsat.exists_refutation_size "
                  "BinaryRamsey.Unsat.pc_complete BinaryRamsey.unsat_iff_exists_refutation "
                  "BinaryRamsey.Paper.unsat_iff_homogeneous_free"),
    "def:detect": "Ramsey.Regular",
    "lem:split": "Ramsey.Palette.regular_iff_split",
    "lem:descent": "Ramsey.descend Ramsey.ideal_mono Ramsey.Palette.full_of_descent",
    "prop:pc": "Ramsey.no_pc_of_regular",
    "lem:exceptional": "Ramsey.Simultaneous.same Ramsey.Simultaneous.exceptions",
    "lem:glue": "Ramsey.glue",
    "lem:retention": "Ramsey.Scale.retention",
    "lem:interpolation": "Ramsey.eval_fraction",
    "lem:round": "Ramsey.Scale.round",
    "prop:prob": "Ramsey.Scale.detect",
    "lem:code": "Ramsey.Scale.controls",
    "lem:regular": "Ramsey.Scale.upper_solution",
    "thm:affine": "Ramsey.CNF.affine",
    "lem:pair": "Ramsey.Parity.rank_pairing",
    "lem:contraction": "Ramsey.Parity.mean_drop Ramsey.Parity.cost_mono",
    "lem:common": "Ramsey.Parity.common_multiplier",
    "lem:lift": "Ramsey.Witnesses.strong",
    "lem:packing": "Ramsey.Scale.packed",
    "prop:uniform": "Ramsey.Scale.prefix_solution",
    "eq:first": "Ramsey.ramsey_first_cube BinaryRamsey.unsat_of_not_bad Ramsey.expect_simple",
}


def edit_records(info):
    base = ROOT / "resilience"
    path = base / "inventory.tsv"
    need(digest(path) == "ce725b60645f86cc57284fbc65f05740fd60b13b111ed67eb6b5b7ad48c320f9",
         "resilience inventory")
    for line in path.read_text(encoding="utf-8").splitlines():
        kind, name, module, lo, hi, tag, unsafe, axioms, deps = line.split("\t")
        need(kind == "D" and name not in info and unsafe == "false", name)
        need(module in ("Edits", "EditNumbers", "EditGoal", "Resilience"), module)
        need(axioms == "-" or set(axioms.split(",")) <= ALLOWED, name)
        info[name] = (module, lo, hi, tag, unsafe, axioms, deps)
    need(len(info) == 1323 + 73, "extra names")
    thm = "BinaryRamsey.Paper.resilience"
    goal = "BinaryRamsey.Paper.ResilienceGoal"
    record = (base / "types.txt").read_text(encoding="utf-8").splitlines()
    need(record[1].split("\t") == [thm, goal, info[thm][0], info[goal][0]], "resilience target")
    need(info[thm][3] == "thm" and info[goal][3] == "def", "resilience roles")
    print("Resilience records: four more modules, 73 declarations and one target pair.")
    return info


def align(items, info):
    rows = [s.split("\t") for s in (V / "correspondence.tsv").read_text(encoding="utf-8").splitlines()]
    need(rows[0] == ["label", "lean_names", "uses", "scope"], "header")
    need(len(rows) == len(items)+1 and {x[0] for x in rows[1:]} == items, "coverage")
    graph, names = {}, set()
    deps = {n: d[-1].split(",") if d[-1] != "-" else [] for n, d in info.items()}
    need(set(ROOTS) == items, "root coverage")
    for tag, refs, uses, scope in rows[1:]:
        need(scope and refs and set(refs.split()) <= info.keys(), tag)
        roots = set(ROOTS[tag].split())
        linked = set(refs.split())
        need(len(linked) == len(refs.split()) and roots <= linked, "missing or repeated link " + tag)
        need(linked <= closure(deps, roots), "unrelated declaration " + tag)
        names.update(linked)
        graph[tag] = [] if uses == "-" else uses.split()
        need(set(graph[tag]) <= items, tag)
    for tag in graph:
        need(tag not in closure(graph, graph[tag]), "cycle at " + tag)
    need(closure(graph, ["thm:main", "thm:block", "cor:edits"]) == items, "unused item")
    print(f"Correspondence: all 24 numbered items and the first moment, {len(names)} Lean names.")
    print("All helper links are in the local dependency closures of their stated roots.")


def check():
    entries = manifest(ROOT / "SHA256SUMS")
    need(PAPER_PDF in entries, "missing paper PDF in manifest")
    need("verification/formal.sha256" in entries and digest(V / "formal.sha256") == CORE,
         "formal manifest")
    proof = manifest(V / "formal.sha256")
    need(len(proof) == 117 and proof == {k: v for k, v in entries.items() if k.startswith("formal/")},
         "formal scope")
    print(f"Matched {len(entries)} release checksums, including 117 formal files.")
    align(paper(entries), edit_records(compiled(proof)))
    print("Consistency checks passed. No compiler or proof kernel was run.")


if __name__ == "__main__":
    check()
