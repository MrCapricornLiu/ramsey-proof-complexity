**Chenghao Liu and GPT 6.3 Astra** · Preprint v1.0.0

[Read the paper](https://github.com/MrCapricornLiu/ramsey-proof-complexity/blob/v1.0.0/Polynomial%20Calculus%20and%20Resolution%20over%20Parities%20on%20Random%20Ramsey%20Formulas.pdf) · [Browse the Lean proofs](https://github.com/MrCapricornLiu/ramsey-proof-complexity/blob/v1.0.0/verification/INDEX.md) · [Reproduce the checks](https://github.com/MrCapricornLiu/ramsey-proof-complexity/blob/v1.0.0/REPRODUCE.md)

Let $G$ be a random graph on $N=2^m$ vertices with edge probability $1/2$. The binary Ramsey formula asserts the existence of a clique or an independent set of size $3m$. We prove that with high probability, simultaneously for all vertex labelings, the minimum polynomial calculus refutation degree is $\Theta(m^2)$ over every field and the shortest resolution over parities refutation has $2^{\Theta(m^2)}$ nodes.

For every fixed $0<\varepsilon\le 1$, the lower bounds persist up to constant factors after an adversary changes at most $N^{2-\varepsilon}$ edges, provided the resulting formula remains unsatisfiable.

This release includes the PDF, LaTeX sources, Lean 4 proofs, a statement-by-statement index and verification scripts. The [verification report](https://github.com/MrCapricornLiu/ramsey-proof-complexity/blob/v1.0.0/VERIFICATION.md) describes the formal results and the scope of the recorded checks.

The paper and documentation are licensed under CC BY 4.0. The Lean proofs and scripts use the MIT License. See the [license terms](https://github.com/MrCapricornLiu/ramsey-proof-complexity/blob/v1.0.0/LICENSE).

PDF SHA-256 · `b3c1f3078d0fbd82b06a525acfe8348a9f19cba843c8795c4b9897c336cd95d7`
