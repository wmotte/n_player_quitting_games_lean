# Statement map: the paper’s statements and their Lean counterparts

Paper: ‘Periodic approximate equilibria in n-player quitting games’ (preprint on HexagonMath).

Status values:

- **proved**: there is a theorem in Lean that states this result from the paper, or a stronger form of it. It is proved from the definitions in `Sublevel/Game.lean`. Every statement that uses the degree takes an extra argument `deg : ModTwoDegree n`. See ‘What is assumed’ in `README.md`.
- **outside**: there is no corresponding Lean statement, and an explanation of why not.

All names are prefixed by at least `Sublevel`, and possibly one or more further namespaces as indicated in the various tables. All file names are relative to `Sublevel/`.  The file `scripts/check_axioms.lean` checks that none of the theorems requires more than `propext`, `Classical.choice` and `Quot.sound`.

## Differences of form

- Dates start at 0 in the Lean files, and at 1 in the paper. A period of length ℓ means that `σ i (t + ℓ) = σ i t` for all t. Also, the evaluation weight `θ t` in the Lean files is θ_{t+1} in the paper, and the geometric weights are λ(1-λ)^t.
- W is defined in the paper as the maximum range of payoffs to any player, over all non-empty sets of players who quit. The theorems in Lean are true for any W with `r S i - r S' i ≤ W` whenever S, S' are non-empty, and a larger W only gives weaker conclusions. On the other hand, in the statement of the Corollary on uniformity, M is required to bound `r S i - r S' i` for all S, S', including ∅, just as in the paper.
- The theorem on reachability is proved in the stronger form `0 < survTo σ t` for all t.
- The theorems of Section 3 are proved under the same hypotheses, but the proof has two variations. b is taken to be the inf of levels at which the component of v meets T, so there is no inf over paths. At the end of the proof, U is replaced by the compact shell `{x ∈ B : infDist x F = r/2}`, on which L > b.
- In 4.3, instead of symmetric coins, we use an involution interchanging the two draws for one player, and conclude as in the paper that P(tie in B) ≤ 2q_B².
- In 4.4, to perturb rates to lie in (0, 1), we use a Lipschitz bound instead of uniform draws: changing the rates changes the payoff in the first period by at most 2A times the ℓ¹ distance of the two rate vectors. This is then extended to all stages in `abs_stagePay_sub_le`.
- In Section 5 the logarithms are replaced by product inequalities, yielding intermediate constants no worse than those in the paper.

## The game and the results

| Paper | Lean | Status |
|---|---|---|
| Quitting game, profiles, payoffs, ordinary ε-equilibrium | `Profile`, `IsProfile`, `survTo`, `payoff`, `deviate`, `IsEpsEq` (`Game.lean`) | definition |
| Theorem 1, existence for every game | `exists_eps_eq` (`Game.lean`) | proved |
| Theorem 1, period at most ⌊B_n W/ε⌋ + 1 with every repetition reachable | `exists_periodic_Bn` (`Period/Main.lean`). With 4n in place of B_n: `exists_periodic`. For any merge cost: `exists_periodic_of` | proved |
| Theorem 1, bounded private dates if r_i({j}) ≤ r_i({i}) for some i ≠ j | `exists_eps_eq_bounded`, `BoundedStop` (`Game.lean`) | proved |
| Theorem 1, exact stationary equilibrium if no such pair exists | `exists_stationary_exact` (`Period/Stationary.lean`): `IsEpsEq r 0`, period one, every quit probability below one | proved |
| Theorem 2, upper bound P_n(ε) ≤ ⌊B_n/ε⌋ + 1 | `period_upper` (`Period/Main.lean`), for payoffs in [0, 1] | proved |
| Theorem 2, lower bound 1/(2·10⁶ε) < P_n(ε) for n ≥ 3, ε ≤ 1/(2000n) | `period_lower` (`Period/Lower.lean`): one table `lowTable` with entries in [0, 1] such that every period of every ε-equilibrium exceeds 1/(2·10⁶ε) | proved |

## Section 1. Payoffs and responses

| Paper | Lean | Status |
|---|---|---|
| 1.1 Private dates, laws of stopping dates | `Dates.lawsOf`, `Dates.dpay`, `Dates.payoff_eq_dpay`, `Dates.lawOf_condSeq` (`Period/Dates.lean`, `Period/Bridge.lean`) | proved |
| 1.1 A random deviation date averages fixed dates | `Dates.dpay_update_le` | proved |
| 1.2 Normalization, gains scale by one positive factor | `Sem.normTab`, `Sem.payoff_normTab` (`Semantics/Normalize.lean`) | proved |
| 1.2 Total mass one, summability of payoffs | `Sem.hasSum_mass`, `Sem.summable_term` (`Semantics/Series.lean`) | proved |
| 1.3 Equation (1), prepending a date, a deviator may wait | `Sem.payoff_cons`, `Sem.Zsup_cons`, `Sem.pair_cons` (`Semantics/Deviation.lean`) | proved |
| 1.3 The closure K, compact, closed under (1), gap μ | `Sem.hull`, `Sem.hull_prepend`, `Sem.hull_gap` (`Semantics/Hull.lean`) | proved |
| 1.4 Floors a_i and the floor bound | `Sem.floorVal`, `Sem.floor_bound_of` (`Semantics/Floor.lean`) | proved |
| 1.4 Inequality (2), some player is low | `Sem.low_ineq_of` (`Semantics/Floor.lean`), `Sem.hull_low_exists` (`Semantics/Hull.lean`) | proved |
| Output of section 1 | `CoreData` (`OneDate.lean`), `Sem.coreData` | proved |
| Proof by contradiction over a class of profiles closed under prepending | `eq_of_class` (`Game.lean`) | proved |

## Section 2. A decreasing measure of error

| Paper | Lean | Status |
|---|---|---|
| One-date multilinearity, W_i = A_i + U_i D_i | `Concrete.out_coord`, `Concrete.waitPay_sub` (`Concrete/Algebra.lean`) | proved |
| 2.1 The box B and its invariance | `Concrete.Bbox`, `Concrete.out_mem` (`Concrete/Descent.lean`) | proved |
| 2.2 The function L, continuity, L ≥ μ − e | `Concrete.Lfun`, `Concrete.continuous_Lfun`, `Concrete.Lfun_ge` | proved |
| 2.3 Inequality (3) | `Concrete.dist_out_le`, `Concrete.wt_out_le` | proved |
| 2.3 Every active Nash step lowers the error | `Concrete.wt_strict`, `Concrete.descent` | proved |
| 2.4 Boundary estimate near indifference | `Concrete.exists_beta`, `Concrete.seg_bound`, `Concrete.boundary` (`Concrete/Boundary.lean`) | proved |

## Section 3. Why the error cannot keep decreasing

| Paper | Lean | Status |
|---|---|---|
| Mod-2 degree, properties 1 to 4 | `ModTwoDegree` (`Degree.lean`) | interface, see `README.md` |
| 3.1 Projected Nash map, roots are Nash profiles, total degree one, idle profile | `Concrete.fmap`, `Concrete.root_isNash`, `Concrete.total_degree`, `Concrete.idle_id` (`Concrete/Nash.lean`) | proved |
| 3.1 Degree of an isolated root set, excision | `rootDeg`, `deg_eq_of_isolates` (`Topology/RootDeg.lean`) | proved |
| 3.1 Lemma S | `lemmaS` (`Topology/RootDeg.lean`), `CoreHyp.actDeg_locConst` (`Core.lean`) | proved |
| 3.1 Lemma A | inside `no_core` (`Core.lean`) | proved |
| 3.2 Components of strict sublevels, relative openness | `sublComp`, `sublComp_open` (`Topology/Components.lean`) | proved |
| 3.2 I(C, C) constant on C, the idle profile contributes one | `CoreHyp.outDeg_const`, `CoreHyp.outDeg_eq_one` (`Core.lean`) | proved |
| 3.2 to 3.3 Cover-minimal V, level b, set F, final contradiction | `no_core` (`Core.lean`), hypotheses `CoreHyp` built by `Concrete.coreHyp` | proved |
| No positive minimum | `no_positive_minimum` (`Main.lean`) | proved |

## Section 4. From bounded dates to a periodic equilibrium

| Paper | Lean | Status |
|---|---|---|
| 4.1 Which dates can we merge? | `Dates.exists_blocks` (`Period/Merge.lean`) | proved |
| 4.2 The cost of a new tie, 2nW/k per comparison | `Dates.dpay_push`, `Dates.sum_indep`, `Dates.card_tmin_le`, `Dates.prob_change_le`, `Dates.merge` | proved |
| 4.3 A bound independent of the number of players, 8W/k | `Dates.merge16`, `Dates.sum_two16`, `Dates.tie16_le`, `Dates.exists_blocks16` (`Period/Merge16.lean`) | proved |
| 4.3 The constant B_n = 4 min(n, 4) | `Periodic.bconst`, `Periodic.mergeWith_Bn` (`Period/MergeBn.lean`) | proved |
| 4.4 Making every repetition reachable | `Periodic.MergeWith`, `Periodic.periodic_of_merge`, `Periodic.reachable_of` (`Period/Periodic.lean`), `Sem.abs_payoff_sub_le` (`Period/Perturb.lean`) | proved |

## Section 5. A lower bound on the shortest period

| Paper | Lean | Status |
|---|---|---|
| 5.1 to 5.4 The cyclic game, the other players, quitting at a chosen date or waiting forever, why the payoffs cannot add up | `lowTable`, `period_lower` (`Period/Lower.lean`, `Period/LowerAux.lean`), with d = 200ε and α = 1/100 | proved |

## Section 6. Consequences

| Paper | Lean | Status |
|---|---|---|
| 6.1 Evaluations by weights θ | `stagePay`, `evalPay`, `IsWeights`, `IsEpsEqEval`, `avgWeights`, `geoWeights` (`Period/Eval.lean`) | definition |
| 6.1 Corollary (Uniformity) | `uniformity_Bn`, with 4n: `uniformity`, for any merge cost: `uniformity_of`. Steps `uniform_of_bounded`, `uniform_stationary` (`Period/Uniform.lean`) | proved |
| 6.2 Theorem 3 (Patience in a fixed game), necessity | `patGame`, `patience_avg` (w = 1/T), `patience_geo` (w = λ), `pat_core` (`Period/Patience.lean`) | proved |
| 6.2 Theorem 3, sufficiency of sup θ ≤ ε² | `patience_stationary`, for 0 < ε ≤ 1 | proved |
| 6.3 Finite search for rational data, bounded case | `finite_search_Bn`: for N > 4nkW/g a repetition of laws on a 1/N grid is an ε-equilibrium. `isEpsEq_perOf_iff`: testing the dates and ‘never’ for each player suffices. `Dates.round_law`, `Dates.abs_dpay_sub_le` (`Period/Search.lean`) | proved |
| 6.3 Finite search, stationary case with a rational rate | `exists_stationary_exact` gives some rate, not a rational one | outside |
| 6.4 Corollary (Several quitting actions) | Lean has one quit action per player. The corollary needs sections 1 to 3 again over simplices with a Euclidean projection | outside |
| Future directions | no claims | |
