# What the proofs and checks cover

[Article-to-Lean index](verification/INDEX.md) · [Run the checks](REPRODUCE.md) · [Formalization appendix](paper/verification.tex)

## Mathematical scope

The two main results are formalized. Their targets are closed propositions. In particular the Ramsey result includes existence of refutations, both cost bounds and unsatisfiability in one event. A lower bound alone could hold vacuously on satisfiable formulas.

- [The finite target](formal/Ramsey/Paper/Statement.lean) fixes a split of the address bits, averages over all simple graphs, then tests success for every permutation. Each numbering has its own prefix choice valid over all fields. In `event`, `interval` requires a least element. For polynomial calculus the underlying set records feasible degree budgets. The limiting target concerns success of the simultaneous cost and unsatisfiability event. It omits the extra prefix witness. See [the proofs](formal/Ramsey/Paper/Results.lean).
- [The multipartite targets](formal/Ramsey/Scale/Challenge.lean) put the existential choice of a bad field **inside** the failure event. `UpperGoal` bounds failure of the graph test, `DegreeGoal` bounds the probability of a low-degree refutation, and `PrefixGoal` amplifies the test over a finite family of transformations. The remaining goal definitions in that file are outside the paper's claims. Only the named targets count as results.
- [The original DAG target](formal/Ramsey/Challenge.lean) has a [separate proof](formal/Ramsey/Solution.lean) for fixed labels. It is also a mathematical consequence of the simultaneous theorem. A tree can be listed in topological order without increasing its node count.
- [Two general CNF statements](formal/Ramsey/Paper/Clauses.lean) express the truth-table upper bound and soundness, and the conditional semantic size theorem. [The latter proof](formal/Ramsey/Paper/ClauseBounds.lean) constructs the necessary input certificates for arbitrary clauses. The hypotheses on the space in this conditional theorem are discharged in the Ramsey application.

A labeling is shared by all positions. The selector is a proof variable. Edges of the fixed graph are parameters. In parts of the formalization an edge is the exclusive-or of the two directed bits. Distinct unordered edges then have independent fair values in the uniform sample. The Ramsey event quantifies over all representations and requires one to exist. A parity proof is a sequence with references to earlier entries. Unrestricted reuse and repeated predecessors are permitted. The semantic model uses sets of falsifying assignments, so the conclusion of a binary inference is contained in the union of its two premises.

The formal field quantifier ranges over `Type` with a field structure. An alleged finite refutation over a larger field uses only finitely many coefficients. These belong to a countable subfield, which can be transported to a small carrier. This last observation and the discussion of tree proofs are mathematical explanations. Other expository material includes order notation, input-length estimates, comparisons with prior work, the polynomial calculus monomial count deduced from the size–degree theorem, the extension to other clique sizes in Section 7.3, the remaining deductions in Appendix A and the examples. These are outside the kernel claims. The formal argument for the main results does not require the alternative calculation.

## Corollary 7.3

[EditGoal.lean](resilience/EditGoal.lean) states the finite bound at the threshold in Appendix B. The event quantifies over all edited graphs within the prescribed distance and all vertex permutations. The distance counts the symmetric difference of unordered edge sets. [Edits.lean](resilience/Edits.lean) covers that ball by permutations of graph space. [EditNumbers.lean](resilience/EditNumbers.lean) bounds the cost of the union bound, with slack for more tests than the proof needs. [Resilience.lean](resilience/Resilience.lean) applies the main project's packing and restriction arguments.

This proof has its own [exact type check](resilience/Types.lean), [type output](resilience/types.txt), and [record of 73 declarations](resilience/inventory.tsv) for four additional modules. The [negative control](resilience/Negative.lean) has the same name with an extra premise and is compiled separately. The control and the inspection code are outside the proof imports.

Two fresh builds reused locked external packages. They gave identical type records, declaration inventories and exports. Both exports passed the six checkers listed below. The comparator rejected the additional premise. The export contains 40,674 declarations including dependencies, with SHA-256 `dd427d2672381297820dc522524479a7bfc0b9a9dab540dbe4e5b095b5440d96`. This check covers the finite lower bounds for existing refutations. Edge changes can make the formula satisfiable.

## Scope of the core runs

The recorded runs cover the [core Lean sources](formal/). Lemma 4.5 is stated separately in the paper. Its entry in the index identifies the corresponding continuation argument.

The input is identified by [formal.sha256](verification/formal.sha256) with SHA-256 `20bd4fd94fb51e3bae85f656e3f4d61cfa522c7f63982c7927808017afdb3c71`. Two fresh project builds used the same locked external packages. Both produced the same declaration inventory, theorem comparisons and serialized signatures.

| What was checked | Evidence and limitation |
|---|---|
| Main entry | [Ramsey.lean](formal/Ramsey.lean) and its imports comprise 109 local modules. The audit, reference and negative control are separate modules. None of these three is imported by the solution. |
| Local constants | [Inventory.lean](verification/Inventory.lean) saw 1329 entries, including six repeated generated equations. The 1323 distinct names include 992 theorems, 296 definitions, nine inductive types, 17 constructors and nine recursors. No unsafe or partial local definition was accepted. |
| Axioms | The [audit](formal/Ramsey/Paper/Audit.lean) prints the axiom sets of 356 names, including 355 theorems and one proof construction. The inventory also checks the transitive axiom sets of the local constants. Only `propext`, `Classical.choice` and `Quot.sound` occur. |
| Target pairs | [Types.lean](verification/Types.lean) checks nine exact matches to closed proposition constants in other modules. An added premise and a changed target are rejected for every pair. See [the output](verification/types.txt). |
| Comparator | The [reference](formal/Ramsey/Paper/Reference.lean) and [solution](formal/Ramsey/Paper/Results.lean) end in separate modules, with 101 shared local modules including [Bounds](formal/Ramsey/Paper/Bounds.lean). Both named statements passed. The [negative control](formal/Ramsey/Paper/Negative.lean) kept the name and added a hypothesis, and was rejected. The shared mathematics limits the independence of this comparison. |
| Proof exports | The two scopes below passed [the name and axiom audit](verification/exports.py) and `lake check --from-export` with the paranoid option. Deleting a theorem, changing its kind or adding an axiom in the decoded table triggered rejection by the audit. These control tests operate on the table. Kernel replay reads the unmodified export. |

Lean's default and paranoid checkers, lean4lean, nanoda, con-leche and con-ron accepted the exports. All checkers for an export use the same data. A separate `lake check` uses the default project target. An export replay establishes acceptance of its input. The manifests, fresh builds and local name tables tie those inputs to the supplied sources.

| Scope | Local names requested | Local names present | Total declared names | Bytes |
|---|---:|---:|---:|---:|
| Selected | 356 | 1131 | 41500 | 305160143 |
| All local names | 1323 | 1323 | 41714 | 305838527 |

The dependency closure of the 356 selected names computed from `ConstantInfo` contains 1127 local names, including the seeds. The exporter may add companion declarations. The last two columns include external dependencies. The checks do not cover unrelated declarations elsewhere in mathlib. Two different project builds produced identical full exports in the tested environment.

| File or generated object | SHA-256 |
|---|---|
| [Inventory](verification/inventory.tsv) | `cfd54fa6cbc183f682f4bd4e609b9800edcb6077c848d2da4fcb01e3659e4f13` |
| [Serialized types](verification/signatures.jsonl) | `345fa7e86f794a7396a01e20660e6988c32cd4ebd13d83b2dde68e7800053491` |
| Selected export | `6db1810f239f9f35a1c101ec2de2e73ace496e30ec8df7947ab6f91b2b4d269c` |
| Full export | `6d4787dbb7961e2722048fb9765ba310a8ffd46e5e268476210fe76a50b866b6` |

## Reading the records

[The inventory](verification/inventory.tsv) is tab-separated. Each `M` row gives a module, count and names. Each `D` row gives a name, module, first and last source lines where available, kind, unsafe flag, axioms and direct local dependencies. Each `T` row gives the pretty-printed type of an audited declaration. The [serialized types](verification/signatures.jsonl) include arguments hidden by pretty printing. [Signatures.lean](verification/Signatures.lean) encodes each name, its universe parameters and the type expression, dropping expression metadata.

The index lists the 24 numbered results and definitions, plus the first moment estimate. Each entry links to the corresponding statements and selected steps. The [offline check](verification/check.py) requires each helper to occur in the compiled local dependency graph of a listed statement for that entry. Some results, such as the reverse simulation and the converse to descent, are proved separately from the main implication.

Two further consequences of iterating descent appear in [CubeBasis](formal/Ramsey/CubeBasis.lean). The declarations `ideal_disjoint` and `array_qr` give the disjointness and rank identities relevant to the additional calculation in Appendix A. They do not formalize the external rank criterion or its full application.

Some intermediate bounds, the coding of finite probabilities and the order of proof steps differ. In particular the formal rank estimate may charge an extra nonnegative error outside the set of low coordinates. Both derivations yield the stated bounds. The correspondence of the models with the mathematical question, the scope of earlier results and the novelty of the argument require review outside the proof checker.
