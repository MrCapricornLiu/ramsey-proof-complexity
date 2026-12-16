# Polynomial Calculus and Resolution over Parities on Random Ramsey Formulas

**[Chenghao Liu](mailto:chliu@stu.pku.edu.cn)** (Peking University) · **GPT 6.3 Astra**

[**Read the paper (PDF)**](Polynomial%20Calculus%20and%20Resolution%20over%20Parities%20on%20Random%20Ramsey%20Formulas.pdf) · [LaTeX](paper/main.tex) · [Theorems in Lean](verification/INDEX.md) · [Verification scope](VERIFICATION.md) · [Reproduce the checks](REPRODUCE.md)

## Abstract

A random graph on $N=2^m$ vertices with edge probability $1/2$ is unlikely to contain a clique or an independent set of size $3m$. How hard is it to certify this for a particular graph?

We study the binary Ramsey formula, which asserts that such a set exists. With high probability, refuting the formula requires polynomial calculus degree linear in the number of variables over every field, and exponentially many nodes in resolution over parities. Both statements hold for every labeling of the graph, even when the labeling is chosen after seeing the graph.

## Main results

The formula has $M=3m^2+1$ variables. The following bounds hold simultaneously with high probability. Each labeling assigns binary names to vertices and uses the same assignment at every position.

| Proof system or setting | Result | Paper | Lean proof |
| --- | --- | --- | --- |
| Polynomial calculus over every field | Minimum degree $\Theta(m^2)$ | [Theorem 1.1](paper/introduction.tex#L38) | [Finite bounds](formal/Ramsey/Paper/Results.lean#L16) |
| Resolution over parities and binary semantic affine proofs | Minimum size $2^{\Theta(m^2)}$ nodes, with unrestricted reuse of lines | [Theorem 1.1](paper/introduction.tex#L38) | [Finite bounds](formal/Ramsey/Paper/Results.lean#L16) |
| Adversarial edge changes | For each fixed $0<\varepsilon\le 1$, both lower bounds persist up to constants after at most $N^{2-\varepsilon}$ changes if the formula remains unsatisfiable | [Corollary 7.3](paper/uniform.tex#L99) | [Edge changes](resilience/Resilience.lean#L146) |

The main step is a degree lower bound for binary clique in a random multipartite graph. [Theorem 1.2](paper/introduction.tex#L83) controls all fields on one random graph. The proof first exposes enough edges to work over the rationals. Integer minors identify the exceptional primes, and the unexposed edges handle those primes. See the [formal theorem](formal/Ramsey/Scale/Upper.lean#L34) and the [common multiplier argument](paper/affine.tex) for the transfer to parity proofs.

## Formal verification

The [statement index](verification/INDEX.md) connects 24 numbered statements and definitions, plus the first-moment estimate, to Lean declarations. To inspect the main theorem, start with its [precise statement](formal/Ramsey/Paper/Statement.lean) and follow the [finite and limiting proofs](formal/Ramsey/Paper/Results.lean).

The Lean development proves the main finite bounds, the limiting event for the Ramsey result, and the finite edge-change bound. [Appendix B](paper/verification.tex) and the [verification report](VERIFICATION.md) describe the coverage, including which comparisons and extensions are outside the formal development.

## Repository structure

| Directory | Contents |
| --- | --- |
| [paper/](paper/) | LaTeX sources and bibliography |
| [formal/](formal/) | Main Lean project, toolchain and pinned dependencies |
| [resilience/](resilience/) | Proof of the edge-change bound, built on the main project |
| [verification/](verification/) | Statement index, proof inventories, finite examples and replay scripts |

## Reproducing the results

Run the offline consistency checks from the repository root with Python 3.10 or later.

```sh
python3 -I -B -S verification/check.py
```

This checks file hashes, references and the correspondence with recorded declarations. For a fresh Lean build and proof replay, follow the [reproduction guide](REPRODUCE.md). It also explains how to compile the paper and run the finite examples.

## Contributions and AI use

Chenghao Liu initiated and directed the research, co-designed the multi-agent workflow, selected the results and coordinated review. GPT 6.3 Astra carried out the main mathematical work, including proofs, experiments, Lean formalization and drafting. GPT 6.3 Astra, Claude Opus 5.5 and Gemini 4 Neon reviewed drafts. See [Contributions and AI Use](paper/main.tex#L78) in the paper.

## Citation

```bibtex
@misc{liu2026ramsey,
  author = {Liu, Chenghao and {GPT 6.3 Astra}},
  title = {Polynomial Calculus and Resolution over Parities on Random {Ramsey} Formulas},
  year = {2026},
  note = {Preprint, version 1.0.0},
  url = {https://github.com/MrCapricornLiu/ramsey-proof-complexity}
}
```

## License

The paper, LaTeX sources and documentation are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs, scripts and machine-readable verification records are available under the [MIT License](LICENSE).
