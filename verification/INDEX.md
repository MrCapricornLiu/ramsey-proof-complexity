# From the article to Lean

The first link in each entry points to the paper. The declaration links open the corresponding Lean source. The dependencies describe the mathematical argument. The last column of [the compiled inventory](inventory.tsv) on each `D` row gives the direct local dependencies of the Lean declaration.

## Statements to start with

| Claim | Target | Proof |
|---|---|---|
| Original finite bound | [`BinaryRamsey.FiniteGoal`](../formal/Ramsey/Challenge.lean#L12) | [`BinaryRamsey.finite_bound`](../formal/Ramsey/Solution.lean#L25) |
| Original DAG limit | [`BinaryRamsey.Goal`](../formal/Ramsey/Challenge.lean#L8) | [`BinaryRamsey.ramsey_dag`](../formal/Ramsey/Solution.lean#L39) |
| Regularity | [`Ramsey.Scale.UpperGoal`](../formal/Ramsey/Scale/Challenge.lean#L21) | [`Ramsey.Scale.upper_solution`](../formal/Ramsey/Scale/Upper.lean#L27) |
| Multipartite degree | [`Ramsey.Scale.DegreeGoal`](../formal/Ramsey/Scale/Challenge.lean#L27) | [`Ramsey.Scale.degree_solution`](../formal/Ramsey/Scale/Upper.lean#L34) |
| Packing and union bound | [`Ramsey.Scale.PrefixGoal`](../formal/Ramsey/Scale/Challenge.lean#L34) | [`Ramsey.Scale.prefix_solution`](../formal/Ramsey/Scale/Upper.lean#L89) |
| Simultaneous finite event | [`BinaryRamsey.Paper.FiniteGoal`](../formal/Ramsey/Paper/Statement.lean#L35) | [`BinaryRamsey.Paper.finite`](../formal/Ramsey/Paper/Results.lean#L16) |
| Simultaneous limit | [`BinaryRamsey.Paper.LimitGoal`](../formal/Ramsey/Paper/Statement.lean#L45) | [`BinaryRamsey.Paper.asymptotic`](../formal/Ramsey/Paper/Results.lean#L39) |
| CNF upper bound | [`Ramsey.CNF.UpperGoal`](../formal/Ramsey/Paper/Clauses.lean#L48) | [`Ramsey.CNF.upper`](../formal/Ramsey/Paper/ClauseBounds.lean#L121) |
| Affine lower bound | [`Ramsey.CNF.AffineGoal`](../formal/Ramsey/Paper/Clauses.lean#L54) | [`Ramsey.CNF.affine`](../formal/Ramsey/Paper/ClauseBounds.lean#L184) |
| Edge changes | [`BinaryRamsey.Paper.ResilienceGoal`](../resilience/EditGoal.lean#L28) | [`BinaryRamsey.Paper.resilience`](../resilience/Resilience.lean#L146) |

## Proof in article order

### [Theorem 1.1](../paper/introduction.tex#L38) · Ramsey formulas under every labeling

Exact finite event and limit. The big-Theta descriptions follow on paper. The DAG target also has a separate proof for the original labeling.

Uses [Proposition 7.2](../paper/uniform.tex#L33), [Lemma 6.1](../paper/transfer.tex#L24), [Lemma 2.2](../paper/models.tex#L109), [First moment](../paper/uniform.tex#L59).

[`BinaryRamsey.Paper.finite`](../formal/Ramsey/Paper/Results.lean#L16) · [`BinaryRamsey.Paper.asymptotic`](../formal/Ramsey/Paper/Results.lean#L39) · [`BinaryRamsey.Paper.of_common`](../formal/Ramsey/Paper/Bounds.lean#L58) · [`BinaryRamsey.Paper.common_error`](../formal/Ramsey/Paper/Bounds.lean#L31) · [`BinaryRamsey.ramsey_dag`](../formal/Ramsey/Solution.lean#L39)

### [Theorem 1.2](../paper/introduction.tex#L83) · A single multipartite sample over all fields

Exact probability bound including existence of a field inside the failure event.

Uses [Lemma 4.8](../paper/random.tex#L480), [Proposition 3.4](../paper/descent.tex#L149).

[`Ramsey.Scale.degree_solution`](../formal/Ramsey/Scale/Upper.lean#L34)

### [Definition 2.1](../paper/models.tex#L73) · Falsifying sets and semantic refutations

The two systems and their comparison on the Ramsey inputs. Only the forward simulation is needed for the lower bound. Repeated predecessors and weakened semantic inputs are allowed.

[`BinaryRamsey.Refutation`](../formal/Ramsey/Model.lean#L51) · [`Ramsey.Parity.Refutation`](../formal/Ramsey/Parity.lean#L39) · [`BinaryRamsey.affineProof`](../formal/Ramsey/Bridge.lean#L111) · [`BinaryRamsey.flat_clause`](../formal/Ramsey/Reverse.lean#L82) · [`BinaryRamsey.reverse_simulation`](../formal/Ramsey/Reverse.lean#L239)

### [Lemma 2.2](../paper/models.tex#L109) · An exact truth-table proof and soundness

The exact truth-table bound and semantic soundness for arbitrary CNFs. The PC upper bound and graph correspondence use the Ramsey instance.

Uses [Definition 2.1](../paper/models.tex#L73).

[`Ramsey.CNF.upper`](../formal/Ramsey/Paper/ClauseBounds.lean#L121) · [`Ramsey.CNF.violated_input`](../formal/Ramsey/Paper/ClauseBounds.lean#L73) · [`Ramsey.CNF.derive_by_splitting`](../formal/Ramsey/Paper/ClauseBounds.lean#L96) · [`BinaryRamsey.Unsat.exists_refutation_size`](../formal/Ramsey/Completeness.lean#L141) · [`BinaryRamsey.Unsat.pc_complete`](../formal/Ramsey/PCComplete.lean#L119) · [`BinaryRamsey.unsat_iff_exists_refutation`](../formal/Ramsey/Completeness.lean#L154) · [`BinaryRamsey.Paper.unsat_iff_homogeneous_free`](../formal/Ramsey/Paper/Representation.lean#L53)

### [Definition 3.1](../paper/descent.tex#L33) · The deletion test

All sets J contained in the one-position deletion are tested.

[`Ramsey.Detects`](../formal/Ramsey/Definitions.lean#L56) · [`Ramsey.Regular`](../formal/Ramsey/Definitions.lean#L62) · [`Ramsey.low`](../formal/Ramsey/Definitions.lean#L18) · [`Ramsey.lows`](../formal/Ramsey/Definitions.lean#L25) · [`Ramsey.vanish`](../formal/Ramsey/Definitions.lean#L33)

### [Lemma 3.2](../paper/descent.tex#L83) · Splitting cancellations

Both directions for finite families of legal tuples. This equivalence is proved separately. The Lean proof of descent performs the splitting directly.

Uses [Definition 3.1](../paper/descent.tex#L33).

[`Ramsey.Palette.regular_iff_split`](../formal/Ramsey/Palette/Characterization.lean#L88) · [`Ramsey.Palette.split_eq`](../formal/Ramsey/Palette/Characterization.lean#L29) · [`Ramsey.Palette.regular_of_split`](../formal/Ramsey/Palette/Characterization.lean#L68)

### [Lemma 3.3](../paper/descent.tex#L116) · Removing the top layer

The proof of descent combines splitting with projection outside the chosen set. The opposite inclusion uses monotonicity and the definition of the width space. The necessity of the full-J tests is a separate result.

Uses [Lemma 3.2](../paper/descent.tex#L83).

[`Ramsey.descend`](../formal/Ramsey/Descent.lean#L118) · [`Ramsey.ideal_mono`](../formal/Ramsey/Descent.lean#L22) · [`Ramsey.lower_part`](../formal/Ramsey/Descent.lean#L73) · [`Ramsey.restore_outside`](../formal/Ramsey/Descent.lean#L48) · [`Ramsey.Palette.full_of_descent`](../formal/Ramsey/Palette/Necessity.lean#L73)

### [Proposition 3.4](../paper/descent.tex#L149) · The polynomial calculus invariant

The input axioms use pair exclusions. Degree is the syntactic total degree after collecting terms.

Uses [Lemma 3.3](../paper/descent.tex#L116).

[`Ramsey.PC`](../formal/Ramsey/Calculus.lean#L12) · [`Ramsey.pc_invariant`](../formal/Ramsey/Calculus.lean#L57) · [`Ramsey.const_not_ideal`](../formal/Ramsey/Calculus.lean#L89) · [`Ramsey.no_pc_of_regular`](../formal/Ramsey/Calculus.lean#L104)

### [Lemma 4.1](../paper/random.tex#L47) · Exceptional characteristics

The ranks of the fixed zero-one matrices used here depend only on the characteristic. Four matrices suffice for each test.

Uses [Definition 3.1](../paper/descent.tex#L33).

[`Ramsey.detects_eq`](../formal/Ramsey/Characteristic.lean#L46) · [`Ramsey.rank_exceptional`](../formal/Ramsey/RankPrimes.lean#L111) · [`Ramsey.Simultaneous.same`](../formal/Ramsey/Simultaneous/Transfer.lean#L26) · [`Ramsey.Simultaneous.exceptions`](../formal/Ramsey/Simultaneous/Transfer.lean#L36)

### [Lemma 4.2](../paper/random.tex#L92) · Gluing two thinnings

The common part is tested only when the coordinate is in J.

Uses [Definition 3.1](../paper/descent.tex#L33).

[`Ramsey.glue`](../formal/Ramsey/Glue.lean#L58) · [`Ramsey.glue_slices`](../formal/Ramsey/Glue.lean#L37)

### [Lemma 4.3](../paper/random.tex#L126) · Rank under independent thinning

Finite marks implement rational rates. One error works for all fields and subspaces. Lean charges a possible core error even outside J.

Uses [Lemma 4.2](../paper/random.tex#L92).

[`Ramsey.Scale.cut_cost`](../formal/Ramsey/Scale/Average.lean#L20) · [`Ramsey.Scale.averaged`](../formal/Ramsey/Scale/Average.lean#L48) · [`Ramsey.Scale.retention`](../formal/Ramsey/Scale/Keep.lean#L38)

### [Lemma 4.4](../paper/random.tex#L226) · Finding an unused label

Evaluation on the remaining labels, reconstruction and a rank bound.

[`Ramsey.interpolation`](../formal/Ramsey/Interpolate.lean#L9) · [`Ramsey.eval_fraction`](../formal/Ramsey/Evaluate.lean#L43)

### [Lemma 4.5](../paper/random.tex#L290) · One round of adaptive exposure

Lean uses a continuation bound for the sampled code. It adds the risk of any continuation after successful detection. The paper states a rank bound for one round under explicit hypotheses.

Uses [Lemma 4.4](../paper/random.tex#L226).

[`Ramsey.Scale.round`](../formal/Ramsey/Scale/Rounds.lean#L21) · [`Ramsey.Scale.row_step`](../formal/Ramsey/Scale/Contraction.lean#L25) · [`Ramsey.Scale.continue_bound`](../formal/Ramsey/Scale/History.lean#L25) · [`Ramsey.Scale.moment`](../formal/Ramsey/Scale/Power.lean#L54)

### [Proposition 4.6](../paper/random.tex#L373) · Two rounds of exposure

Retention is applied one level down. Each possible second round uses the same unread rows and recomputes the earlier constraints in its field.

Uses [Lemma 4.1](../paper/random.tex#L47), [Lemma 4.3](../paper/random.tex#L126), [Lemma 4.5](../paper/random.tex#L290).

[`Ramsey.Scale.detect`](../formal/Ramsey/Scale/Induction.lean#L21) · [`Ramsey.Scale.conditional`](../formal/Ramsey/Scale/Rounds.lean#L54) · [`Ramsey.Scale.round`](../formal/Ramsey/Scale/Rounds.lean#L21) · [`Ramsey.Simultaneous.part_le`](../formal/Ramsey/Simultaneous/Partial.lean#L31)

### [Lemma 4.7](../paper/random.tex#L450) · Dimension and distance on the Boolean cube

Spanning-monomial count and minimum support over an arbitrary field.

[`Ramsey.finrank_rm_le`](../formal/Ramsey/CodeBounds.lean#L174) · [`Ramsey.rm_distance`](../formal/Ramsey/CodeBounds.lean#L108) · [`Ramsey.Scale.controls`](../formal/Ramsey/Scale/Upper.lean#L17)

### [Lemma 4.8](../paper/random.tex#L480) · Probability of regularity

Exact simultaneous bound for the fully active sample.

Uses [Proposition 4.6](../paper/random.tex#L373), [Lemma 4.7](../paper/random.tex#L450).

[`Ramsey.Scale.upper_solution`](../formal/Ramsey/Scale/Upper.lean#L27) · [`Ramsey.Scale.all`](../formal/Ramsey/Scale/Induction.lean#L63) · [`Ramsey.Scale.numeric`](../formal/Ramsey/Scale/Numbers.lean#L71)

### [Theorem 5.1](../paper/affine.tex#L26) · The semantic size lower bound

A product of literal factors handles each weakened input. The binary step uses the trichotomy for two affine forms and removes factors one at a time.

Uses [Lemma 5.4](../paper/affine.tex#L134), [Definition 2.1](../paper/models.tex#L73).

[`Ramsey.CNF.affine`](../formal/Ramsey/Paper/ClauseBounds.lean#L184) · [`Ramsey.CNF.clause_product`](../formal/Ramsey/Paper/ClauseBounds.lean#L154) · [`Ramsey.CNF.admissible`](../formal/Ramsey/Paper/ClauseBounds.lean#L178) · [`Ramsey.Parity.affine_size`](../formal/Ramsey/Simulation.lean#L91) · [`Ramsey.Parity.simulate`](../formal/Ramsey/Simulation.lean#L66) · [`Ramsey.Parity.binary_step`](../formal/Ramsey/Simulation.lean#L45) · [`Ramsey.Parity.peel`](../formal/Ramsey/Simulation.lean#L19) · [`Ramsey.Parity.pair_vanish`](../formal/Ramsey/Simulation.lean#L33) · [`Ramsey.Parity.form_trichotomy`](../formal/Ramsey/Flat.lean#L44)

### [Lemma 5.2](../paper/affine.tex#L53) · The binary rank inequality

The formal rank argument uses preimages of the kernels under multiplication.

[`Ramsey.Parity.average_pair`](../formal/Ramsey/Pairing.lean#L62) · [`Ramsey.Parity.rank_pairing`](../formal/Ramsey/Pairing.lean#L100)

### [Lemma 5.3](../paper/affine.tex#L85) · One more factor

One-step bound, including nonincrease at degree zero.

Uses [Lemma 5.2](../paper/affine.tex#L53).

[`Ramsey.Parity.cost_gain`](../formal/Ramsey/Drop.lean#L47) · [`Ramsey.Parity.mean_drop`](../formal/Ramsey/Drop.lean#L55) · [`Ramsey.Parity.cost_mono`](../formal/Ramsey/Drop.lean#L41)

### [Lemma 5.4](../paper/affine.tex#L134) · One multiplier for the whole proof

One function outside the obstruction space for a whole list of flats.

Uses [Lemma 5.3](../paper/affine.tex#L85).

[`Ramsey.Parity.choose_next`](../formal/Ramsey/Weighted.lean#L58) · [`Ramsey.Parity.approx_small`](../formal/Ramsey/Weighted.lean#L100) · [`Ramsey.Parity.common_multiplier`](../formal/Ramsey/Common.lean#L27)

### [Lemma 6.1](../paper/transfer.tex#L24) · Lifting through the prefix restriction

One fixed restriction at a time. The formal application combines the fieldwise implications into the Strong predicate.

Uses [Proposition 3.4](../paper/descent.tex#L149), [Theorem 5.1](../paper/affine.tex#L26), [Lemma 3.3](../paper/descent.tex#L116).

[`Ramsey.Witnesses.strong`](../formal/Ramsey/AllFields.lean#L59) · [`Ramsey.restrict_pc`](../formal/Ramsey/RamseyFormula.lean#L136) · [`Ramsey.no_pc_of_regular`](../formal/Ramsey/Calculus.lean#L104) · [`Ramsey.Parity.obstruction_stable`](../formal/Ramsey/Lift.lean#L77) · [`Ramsey.Parity.obstruction_admissible`](../formal/Ramsey/Lift.lean#L95) · [`Ramsey.Parity.obstruction_proper`](../formal/Ramsey/Lift.lean#L87)

### [Lemma 7.1](../paper/uniform.tex#L16) · Tests on disjoint sets of edges

Prefix injectivity and independence on disjoint inspected edge sets.

[`Ramsey.pack_prefix`](../formal/Ramsey/Packing.lean#L15) · [`Ramsey.Scale.packed`](../formal/Ramsey/Scale/Upper.lean#L56)

### [Proposition 7.2](../paper/uniform.tex#L33) · A union bound over graph transformations

The finite family consists of permutations of the graph sample space. The common restriction can depend on the transformed graph.

Uses [Lemma 4.8](../paper/random.tex#L480), [Lemma 7.1](../paper/uniform.tex#L16), [Lemma 6.1](../paper/transfer.tex#L24).

[`Ramsey.Scale.prefix_solution`](../formal/Ramsey/Scale/Upper.lean#L89) · [`Ramsey.Simultaneous.Common`](../formal/Ramsey/Simultaneous/Challenge.lean#L33)

### [First moment](../paper/uniform.tex#L59) · The first moment for homogeneous sets

The first moment bound and transfer to uniform simple graphs.

[`Ramsey.ramsey_first_cube`](../formal/Ramsey/FirstMoment.lean#L134) · [`BinaryRamsey.unsat_of_not_bad`](../formal/Ramsey/Robust.lean#L61) · [`Ramsey.expect_simple`](../formal/Ramsey/SimpleModel.lean#L69)

### [Corollary 7.3](../paper/uniform.tex#L99) · Resilience under edge changes

The edit set, labeling and field may depend on the graph. The formal bound applies to every refutation. Edits may make the formula satisfiable. The failure probability is at most 2^(-m) for the explicit threshold in Appendix B. See the [additional inventory](../resilience/inventory.tsv).

Uses [Proposition 7.2](../paper/uniform.tex#L33), [Lemma 6.1](../paper/transfer.tex#L24).

[`BinaryRamsey.Paper.resilience`](../resilience/Resilience.lean#L146) · [`BinaryRamsey.Paper.ResilienceGoal`](../resilience/EditGoal.lean#L28) · [`BinaryRamsey.Paper.afterEdits`](../resilience/EditGoal.lean#L13) · [`BinaryRamsey.Paper.edited_tests`](../resilience/Resilience.lean#L117) · [`Ramsey.Edit`](../resilience/Edits.lean#L19) · [`Ramsey.edit_cover`](../resilience/Edits.lean#L84) · [`Ramsey.Parity.edit_union`](../resilience/EditNumbers.lean#L87) · [`Ramsey.Scale.prefix_solution`](../formal/Ramsey/Scale/Upper.lean#L89) · [`Ramsey.Witnesses.strong`](../formal/Ramsey/AllFields.lean#L59)
