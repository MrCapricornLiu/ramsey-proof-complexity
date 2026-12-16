# Reproducing the checks

Start in the repository root. For the offline checks you only need Python 3.10 or later and standard command-line tools. Full proof replay requires Lean and the additional tools listed below. Use a fresh writable copy for builds.

## Paper

For Overleaf, use the contents of [paper/](paper/) with [main.tex](paper/main.tex) at the project root. Use pdfLaTeX with BibTeX and the standard `plain` bibliography style. The TeX inputs and bibliography are relative to that directory. No generated bibliography, figures, fonts, class files or PDFs are required from the authors.

For a source-only compilation check in a fresh copy, use a TeX Live installation with Latin Modern, geometry, the AMS packages, mathtools, microtype and hyperref. Run these commands and inspect `main.log` and `main.blg` for warnings. Omit the draft mode option on all pdfLaTeX passes to produce a PDF at `paper/main.pdf`. The local check used pdfTeX 1.40.22 and BibTeX 0.99d.

```bash
(
    set -eu
    cd paper
    pdflatex -no-shell-escape -draftmode -interaction=nonstopmode -halt-on-error main.tex
    bibtex main
    for pass in 2 3 4
    do
        pdflatex -no-shell-escape -draftmode -interaction=nonstopmode -halt-on-error main.tex
    done
)
```

## Offline checks

Use Python 3.10 or newer. No Python packages are required. Review scripts before running them. Hashes can detect a changed file when the reference list is trusted. They carry no signature.

```bash
(
    set -euo pipefail
    sha256sum --quiet -c SHA256SUMS
    python3 -I -B -S verification/check.py
    python3 -I -B -S verification/examples.py | cmp - verification/examples.txt
)
```

The [consistency checker](verification/check.py) checks the listed bytes, article references, import graph, declaration records, target pairs and [claim map](verification/correspondence.tsv). It reads text and JSON. Extra files such as later build products are outside the checksum list. The [finite checks](verification/examples.py) are deterministic. See [expected output](verification/examples.txt). These commands do not run Lean.

## Toolchain

The replay was tested on Linux x86-64. Use Bash, Git, GNU coreutils, `cmp`, Python 3.10+ and an [Elan installation](https://github.com/leanprover/elan) with its commands on the path. The comparison and default checks need a working `bwrap` with support for user namespaces on the host. The tested installation used bubblewrap 0.6.1. Retain the sandbox. [Lean 4.35.0 release notes](https://lean-lang.org/doc/reference/4.35.0/releases/v4.35.0/) describe `lake check` and `lake comparator`.

The [toolchain](formal/lean-toolchain) specifies Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. [Lake](formal/lakefile.toml) pins mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the supplied [manifest](formal/lake-manifest.json) with its transitive revisions. The directory contains no installed tools, dependencies, compiled Lean files or proof exports.

The first setup may need network access to obtain the toolchain, locked packages and mathlib cache. In a trusted copy, a typical setup is

```bash
(
    set -eu
    cd formal
    elan toolchain install leanprover/lean4:v4.35.0
    lean --version
    lake --version
    lake exe cache get
)
```

A full source build can also use the locked dependencies without the optional mathlib binary cache. The recorded runs reused an existing package cache at the locked revisions, starting without local Ramsey build objects. They do not test a cold download. Avoid updating the dependency manifest. If hardware is limited, allow time and memory for mathlib and proof checking. The example environment used three Lean threads. The dependency cache alone occupied about 7.2 GiB. The two exports together use about 611 MB. A standalone default check can take substantially longer than a project build.

## Replaying Lean

To run the main project and the separate edge-change proof, use

```bash
export LEAN_NUM_THREADS=3
bash verification/replay.sh all
bash resilience/replay.sh
```

The [script](verification/replay.sh) checks the formal file hashes before and after the run. It prints the directory of fresh outputs under `.cache/`. The build and inspection steps run ordinary project code, so run the script only with trusted inputs. To run smaller steps in order, start with

```bash
export LEAN_NUM_THREADS=3
bash verification/replay.sh build
bash verification/replay.sh inspect
```

The remaining modes can be run separately after the build. Every invocation writes to a new directory.

| Mode | Operation | Expected result |
|---|---|---|
| `build` | Build the main import, audit and comparison modules | Successful build and printed axiom reports |
| `inspect` | Read the compiled environment and compare types, inventory and serialized signatures | All three match byte for byte |
| `compare` | Compare the finite and limiting theorems in the two modules, then try the altered statement | Both real targets accepted. The deliberate extra premise is rejected with status 1 and the expected message. The wrapper exits 0 |
| `selected` | Repeat inspection, export 356 names and their dependencies, verify coverage and replay the export | All six checkers accept |
| `all-names` | Repeat inspection, export all 1323 local names in the main import closure and their dependencies, verify coverage and replay | All six checkers accept |
| `default` | Run the separate standard `lake check` on the default target | Lean's default kernel accepts |
| `all` | Run the build, inspection, comparison, both exports and default check in order | Final line `Completed all.` |

The negative control in `compare` intentionally prints an error about `BinaryRamsey.Paper.finite`. The script checks both the error and its exit status. A different error or an unexpected success stops the run. For each export the script calls `lake check --from-export FILE --paranoid` on the newly generated file. For the exact inputs and limitations, see [verification scope](VERIFICATION.md).

## Edge-change proof

After the main build, run the following from the directory containing this guide.

```bash
LEAN_NUM_THREADS=3 bash resilience/replay.sh
```

This [script](resilience/replay.sh) uses the same compiled core and a fresh output directory. It checks the type of the theorem against [the target](resilience/EditGoal.lean), rejects an altered statement that assumes its conclusion and runs the paranoid replay of the proof export. The expected error for the altered statement names `BinaryRamsey.Paper.resilience`. A successful run ends with `Resilience replay passed.` The produced export occupies about 293 MB. The comparison of two successful runs is optional.

To compare the declaration inventory after a run, set `OUT` to the absolute path printed in its first line, then run

```bash
(
    set -euo pipefail
    cd formal
    lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; lean --stdin < ../resilience/Inventory.lean' _ "$OUT" |
        cmp - ../resilience/inventory.tsv
    cmp "$OUT/types.txt" ../resilience/types.txt
)
```

For two independent output directories, use their absolute paths as `FIRST` and `SECOND` in the following comparison.

```bash
(
    set -eu
    cd formal
    lake comparator --config ../resilience/positive.json \
        --challenge-from-export "$FIRST/resilience.ndjson" \
        --solution-from-export "$SECOND/resilience.ndjson" --paranoid
)
```
