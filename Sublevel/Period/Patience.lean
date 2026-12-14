import Sublevel.Period.Eval
import Sublevel.Period.Bridge

/-!
# Patience in a fixed game

Section 6.2 of `paper/n_player_periodic_equilibria.tex`, Theorem
"Patience in a fixed game" (`thm:patience`). Players `0` and `1` stand for
the paper's players 1 and 2, and dates start at `0`.

In `patGame` player `0` wins if exactly one player quits and player `1` wins
on a tie or on perpetual waiting. Player `1`'s payoff is the mass of ties plus
the mass of perpetual waiting (`pat_payoff_one`), and its stage payoff at
date `t` is the mass of ties up to `t` plus survival past `t`
(`pat_stage_one`). Payoffs and stage payoffs of the two players sum to one.

`pat_core` is the common argument for any weights `θ` bounded by `w` whose
first `8m` weights carry at least `2mw` as soon as they carry at most `3/4`,
with `m = ⌊1/(64ε)⌋`. The `T`-stage average and geometric weights both have
this property (`patience_avg`, `patience_geo`). In `patience_stationary`
player `0` quits with probability `ε` at each date and player `1` waits
forever; it needs only `0 < ε ≤ 1`.
-/

namespace Sublevel

open Finset Filter Topology

/-- Player 0 wins if exactly one player quits; player 1 wins on a tie or perpetual waiting. -/
def patGame : Finset (Fin 2) → E 2 := fun S ↦ if S.card = 1 then ![1, 0] else ![0, 1]

/-! ### One date -/

lemma pat_fin2 (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

lemma pat_filter : (univ.filter fun S : Finset (Fin 2) ↦ S ≠ ∅) = {{0}, {1}, {0, 1}} := by
  decide

lemma pat_compl0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide

lemma pat_compl1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide

lemma pat_g0 : patGame {0} = ![1, 0] := by simp [patGame]

lemma pat_g1 : patGame {1} = ![1, 0] := by simp [patGame]

lemma pat_g01 : patGame {0, 1} = ![0, 1] := by
  rw [patGame, if_neg (by decide)]

lemma pat_ge : patGame ∅ = ![0, 1] := by
  rw [patGame, if_neg (by decide)]

lemma pat_stop_one (p : E 2) : Sem.stop patGame p 1 = p 0 * p 1 := by
  rw [Sem.stop, pat_filter, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [prob, pat_g0, pat_g1, pat_g01, pat_compl0, pat_compl1]

lemma pat_stop_zero (p : E 2) :
    Sem.stop patGame p 0 = p 0 * (1 - p 1) + (1 - p 0) * p 1 := by
  rw [Sem.stop, pat_filter, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp [prob, pat_g0, pat_g1, pat_g01, pat_compl0, pat_compl1]
  ring

/-! ### Survival of two players -/

lemma pat_survTo_sem (σ : Profile 2) (t : ℕ) : survTo σ t = Sem.survTo σ t := rfl

lemma pat_survTo (σ : Profile 2) (t : ℕ) :
    Sem.survTo σ t = Dates.survOwn (σ 0) t * Dates.survOwn (σ 1) t := by
  rw [Dates.survTo_eq_prod, Fin.prod_univ_two]

lemma pat_survTo_succ (σ : Profile 2) (t : ℕ) :
    Sem.survTo σ (t + 1) = Sem.survTo σ t * ((1 - σ 0 t) * (1 - σ 1 t)) := by
  rw [Sem.survTo_succ, ← Sem.prod_eq_prob, Fin.prod_univ_two]

lemma pat_own_anti {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) : Antitone (Dates.survOwn s) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [Dates.survOwn_succ]
    exact mul_le_of_le_one_right (Dates.survOwn_nonneg hs t) (by linarith [(hs t).1])

lemma pat_own_zero (t : ℕ) : Dates.survOwn (fun _ ↦ (0 : ℝ)) t = 1 := by
  simp [Dates.survOwn]

lemma pat_own_const (x : ℝ) (t : ℕ) : Dates.survOwn (fun _ ↦ x) t = (1 - x) ^ t := by
  simp [Dates.survOwn]

lemma pat_dev00 (σ : Profile 2) (τ : ℕ → ℝ) : deviate σ 0 τ 0 = τ := by
  simp [deviate]

lemma pat_dev01 (σ : Profile 2) (τ : ℕ → ℝ) : deviate σ 0 τ 1 = σ 1 := by
  simp [deviate]

lemma pat_dev11 (σ : Profile 2) (τ : ℕ → ℝ) : deviate σ 1 τ 1 = τ := by
  simp [deviate]

lemma pat_dev10 (σ : Profile 2) (τ : ℕ → ℝ) : deviate σ 1 τ 0 = σ 0 := by
  simp [deviate]

lemma pat_dev_valid {σ : Profile 2} (hσ : IsProfile σ) (i : Fin 2) {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) : IsProfile (deviate σ i τ) :=
  Sem.valid_update hσ hτ

/-! ### The law of one player's date -/

/-- Probability that a player with quit probabilities `s` stops exactly at date `t`. -/
def patLaw (s : ℕ → ℝ) (t : ℕ) : ℝ := s t * Dates.survOwn s t

lemma pat_law_nonneg {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (t : ℕ) : 0 ≤ patLaw s t :=
  mul_nonneg (hs t).1 (Dates.survOwn_nonneg hs t)

lemma pat_sum_law (s : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ range N, patLaw s t = 1 - Dates.survOwn s N := by
  induction N with
  | zero => simp [Dates.survOwn]
  | succ N ih => rw [sum_range_succ, ih, Dates.survOwn_succ, patLaw]; ring

/-- Among the first `N` dates one has probability at most `1/N`. -/
lemma pat_exists_law_le {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) {N : ℕ} (hN : 0 < N) :
    ∃ t < N, patLaw s t ≤ 1 / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le (s := range N) (f := patLaw s)
    (g := fun _ ↦ (1 : ℝ) / N) (nonempty_range_iff.2 hN.ne') (by
      rw [pat_sum_law, sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel hN']
      linarith [Dates.survOwn_nonneg hs N])
  exact ⟨t, mem_range.1 ht, hle⟩

/-- Quit at date `t` and never before. -/
def patQuitAt (t : ℕ) : ℕ → ℝ := fun s ↦ if s = t then 1 else 0

lemma pat_quitAt_valid (t : ℕ) : ∀ s, 0 ≤ patQuitAt t s ∧ patQuitAt t s ≤ 1 := fun s ↦ by
  unfold patQuitAt; split_ifs <;> norm_num

lemma pat_own_quitAt_le {t u : ℕ} (h : u ≤ t) : Dates.survOwn (patQuitAt t) u = 1 :=
  prod_eq_one fun s hs ↦ by simp [patQuitAt, ((mem_range.1 hs).trans_le h).ne]

lemma pat_own_quitAt_gt {t u : ℕ} (h : t < u) : Dates.survOwn (patQuitAt t) u = 0 :=
  prod_eq_zero (mem_range.2 h) (by simp [patQuitAt])

/-! ### Payoffs in the original game -/

/-- Probability of a tie at date `t`. -/
def patTie (σ : Profile 2) (t : ℕ) : ℝ := Sem.survTo σ t * (σ 0 t * σ 1 t)

lemma pat_tie_nonneg {σ : Profile 2} (hσ : IsProfile σ) (t : ℕ) : 0 ≤ patTie σ t :=
  mul_nonneg (Sem.survTo_nonneg hσ t) (mul_nonneg (hσ 0 t).1 (hσ 1 t).1)

lemma pat_tie_term (σ : Profile 2) (t : ℕ) :
    Sem.survTo σ t * Sem.stop patGame (Sem.rates σ t) 1 = patTie σ t := by
  rw [pat_stop_one]; rfl

lemma pat_tie_summable {σ : Profile 2} (hσ : IsProfile σ) : Summable (patTie σ) :=
  (Sem.summable_term patGame hσ 1).congr fun t ↦ pat_tie_term σ t

lemma pat_payoff_one {σ : Profile 2} (hσ : IsProfile σ) :
    payoff patGame σ 1 = ∑' t, patTie σ t + Sem.survInf σ := by
  rw [payoff_eq_sem, Sem.payoff_apply patGame hσ 1]
  simp only [pat_tie_term, pat_ge]
  simp

lemma pat_payoff_one_nonneg {σ : Profile 2} (hσ : IsProfile σ) : 0 ≤ payoff patGame σ 1 := by
  rw [pat_payoff_one hσ]
  exact add_nonneg (tsum_nonneg fun t ↦ pat_tie_nonneg hσ t) (Sem.survInf_nonneg hσ)

lemma pat_payoff_sum {σ : Profile 2} (hσ : IsProfile σ) :
    payoff patGame σ 0 + payoff patGame σ 1 = 1 := by
  have h := Sem.payoff_affine patGame hσ (r' := fun S _ ↦ patGame S 1) (i := 0) (M := -1)
    (k := 1) (fun S ↦ by unfold patGame; split_ifs <;> simp)
  have h' : Sem.payoff (fun S _ ↦ patGame S 1) σ 0 = Sem.payoff patGame σ 1 := by
    rw [Sem.payoff_apply _ hσ, Sem.payoff_apply _ hσ]; rfl
  rw [payoff_eq_sem, h, h']; ring

/-- Player `0` quitting at date `t` earns `1 - Pr(τ₁ = t)`. -/
lemma pat_payoff_quit0 {σ : Profile 2} (hσ : IsProfile σ) (t : ℕ) :
    payoff patGame (deviate σ 0 (patQuitAt t)) 0 = 1 - patLaw (σ 1) t := by
  set σ' := deviate σ 0 (patQuitAt t)
  have hσ' : IsProfile σ' := pat_dev_valid hσ 0 (pat_quitAt_valid t)
  have e0 : σ' 0 = patQuitAt t := pat_dev00 σ _
  have e1 : σ' 1 = σ 1 := pat_dev01 σ _
  have hS : ∀ u, Sem.survTo σ' u = Dates.survOwn (patQuitAt t) u * Dates.survOwn (σ 1) u := by
    intro u; rw [pat_survTo, e0, e1]
  have hinf : Sem.survInf σ' = 0 :=
    Dates.survInf_eq_zero_of hσ' (N := t + 1) (by rw [hS, pat_own_quitAt_gt (by omega), zero_mul])
  have htie : ∑' u, patTie σ' u = patLaw (σ 1) t := by
    rw [tsum_eq_single t]
    · rw [patTie, hS, pat_own_quitAt_le le_rfl, e0, e1, patLaw]
      simp [patQuitAt]; ring
    · intro u hu
      rw [patTie, e0]
      simp [patQuitAt, hu]
  have h1 := pat_payoff_one hσ'
  rw [hinf, htie, add_zero] at h1
  linarith [pat_payoff_sum hσ']

/-- Player `1` quitting at date `t` earns at least `Pr(τ₀ = t)`. -/
lemma pat_payoff_quit1 {σ : Profile 2} (hσ : IsProfile σ) (t : ℕ) :
    patLaw (σ 0) t ≤ payoff patGame (deviate σ 1 (patQuitAt t)) 1 := by
  set σ' := deviate σ 1 (patQuitAt t)
  have hσ' : IsProfile σ' := pat_dev_valid hσ 1 (pat_quitAt_valid t)
  have e0 : σ' 0 = σ 0 := pat_dev10 σ _
  have e1 : σ' 1 = patQuitAt t := pat_dev11 σ _
  have ht : patTie σ' t = patLaw (σ 0) t := by
    rw [patTie, pat_survTo, e0, e1, pat_own_quitAt_le le_rfl, patLaw]
    simp [patQuitAt]; ring
  rw [pat_payoff_one hσ', ← ht]
  exact le_add_of_le_of_nonneg
    ((pat_tie_summable hσ').le_tsum t fun u _ ↦ pat_tie_nonneg hσ' u) (Sem.survInf_nonneg hσ')

/-! ### Stage payoffs -/

lemma pat_term (σ : Profile 2) (s : ℕ) (i : Fin 2) :
    (survTo σ s • ∑ S ∈ univ.filter (fun S : Finset (Fin 2) ↦ S ≠ ∅),
      prob (rates σ s) S • patGame S) i = Sem.survTo σ s * Sem.stop patGame (Sem.rates σ s) i :=
  Sem.term_apply patGame σ s i

lemma pat_stage_apply (σ : Profile 2) (t : ℕ) (i : Fin 2) :
    stagePay patGame σ t i = ∑ s ∈ range (t + 1),
      Sem.survTo σ s * Sem.stop patGame (Sem.rates σ s) i + Sem.survTo σ (t + 1) * patGame ∅ i := by
  rw [stagePay, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun s _ ↦ pat_term σ s i) rfl

lemma pat_stage_one (σ : Profile 2) (t : ℕ) :
    stagePay patGame σ t 1 = ∑ s ∈ range (t + 1), patTie σ s + Sem.survTo σ (t + 1) := by
  rw [pat_stage_apply]
  simp only [pat_tie_term, pat_ge]
  simp

lemma pat_stage_zero (σ : Profile 2) (t : ℕ) :
    stagePay patGame σ t 0 = ∑ s ∈ range (t + 1),
      Sem.survTo σ s * (σ 0 s * (1 - σ 1 s) + (1 - σ 0 s) * σ 1 s) := by
  rw [pat_stage_apply]
  simp only [pat_stop_zero, pat_ge]
  simp [Sem.rates]

lemma pat_stage_sum (σ : Profile 2) (t : ℕ) :
    stagePay patGame σ t 0 + stagePay patGame σ t 1 = 1 := by
  rw [pat_stage_zero, pat_stage_one, ← add_assoc, ← sum_add_distrib]
  have h : ∀ s, Sem.survTo σ s * (σ 0 s * (1 - σ 1 s) + (1 - σ 0 s) * σ 1 s) + patTie σ s =
      Sem.survTo σ s - Sem.survTo σ (s + 1) := fun s ↦ by
    rw [patTie, pat_survTo_succ]; ring
  rw [sum_congr rfl fun s _ ↦ h s, sum_range_sub', Sem.survTo_zero]
  ring

lemma pat_stage_one_nonneg {σ : Profile 2} (hσ : IsProfile σ) (t : ℕ) :
    0 ≤ stagePay patGame σ t 1 := by
  rw [pat_stage_one]
  exact add_nonneg (sum_nonneg fun s _ ↦ pat_tie_nonneg hσ s) (Sem.survTo_nonneg hσ _)

lemma pat_stage_zero_nonneg {σ : Profile 2} (hσ : IsProfile σ) (t : ℕ) :
    0 ≤ stagePay patGame σ t 0 := by
  rw [pat_stage_zero]
  refine sum_nonneg fun s _ ↦ mul_nonneg (Sem.survTo_nonneg hσ s) ?_
  have h0 := hσ 0 s
  have h1 := hσ 1 s
  exact add_nonneg (mul_nonneg h0.1 (by linarith)) (mul_nonneg (by linarith) h1.1)

lemma pat_stage_nonneg {σ : Profile 2} (hσ : IsProfile σ) (i : Fin 2) (t : ℕ) :
    0 ≤ stagePay patGame σ t i := by
  rcases pat_fin2 i with rfl | rfl
  · exact pat_stage_zero_nonneg hσ t
  · exact pat_stage_one_nonneg hσ t

lemma pat_stage_le_one {σ : Profile 2} (hσ : IsProfile σ) (i : Fin 2) (t : ℕ) :
    stagePay patGame σ t i ≤ 1 := by
  have h := pat_stage_sum σ t
  rcases pat_fin2 i with rfl | rfl
  · linarith [pat_stage_one_nonneg hσ t]
  · linarith [pat_stage_zero_nonneg hσ t]

/-! ### Evaluated payoffs -/

variable {θ : ℕ → ℝ}

lemma pat_evalPay (θ : ℕ → ℝ) (σ : Profile 2) (i : Fin 2) :
    evalPay patGame θ σ i = ∑' t, θ t * stagePay patGame σ t i := rfl

lemma pat_eval_summable (hθ : IsWeights θ) {σ : Profile 2} (hσ : IsProfile σ) (i : Fin 2) :
    Summable fun t ↦ θ t * stagePay patGame σ t i :=
  Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hθ.1 t) (pat_stage_nonneg hσ i t))
    (fun t ↦ mul_le_of_le_one_right (hθ.1 t) (pat_stage_le_one hσ i t)) hθ.2.summable

lemma pat_eval_sum (hθ : IsWeights θ) {σ : Profile 2} (hσ : IsProfile σ) :
    evalPay patGame θ σ 0 + evalPay patGame θ σ 1 = 1 := by
  rw [pat_evalPay, pat_evalPay,
    ← (pat_eval_summable hθ hσ 0).tsum_add (pat_eval_summable hθ hσ 1)]
  have h : ∀ t, θ t * stagePay patGame σ t 0 + θ t * stagePay patGame σ t 1 = θ t := fun t ↦ by
    rw [← mul_add, pat_stage_sum, mul_one]
  simp only [h]
  exact hθ.2.tsum_eq

lemma pat_eval_le_one (hθ : IsWeights θ) {σ : Profile 2} (hσ : IsProfile σ) (i : Fin 2) :
    evalPay patGame θ σ i ≤ 1 := by
  rw [pat_evalPay, ← hθ.2.tsum_eq]
  exact Summable.tsum_le_tsum (fun t ↦ mul_le_of_le_one_right (hθ.1 t) (pat_stage_le_one hσ i t))
    (pat_eval_summable hθ hσ i) hθ.2.summable

/-- Player `1` waiting forever receives one in each of the first `N` stages
while player `0` has not quit. -/
lemma pat_eval_wait (hθ : IsWeights θ) {σ : Profile 2} (hσ : IsProfile σ) (N : ℕ) :
    Dates.survOwn (σ 0) N * ∑ t ∈ range N, θ t ≤
      evalPay patGame θ (deviate σ 1 (fun _ ↦ 0)) 1 := by
  set σ' := deviate σ 1 (fun _ ↦ (0 : ℝ))
  have hσ' : IsProfile σ' := pat_dev_valid hσ 1 fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have e0 : σ' 0 = σ 0 := pat_dev10 σ _
  have e1 : σ' 1 = fun _ ↦ 0 := pat_dev11 σ _
  have hst : ∀ t ∈ range N, Dates.survOwn (σ 0) N ≤ stagePay patGame σ' t 1 := by
    intro t ht
    rw [pat_stage_one, pat_survTo, e0, e1, pat_own_zero, mul_one]
    have h1 := pat_own_anti (hσ 0) (show t + 1 ≤ N from mem_range.1 ht)
    have h2 : 0 ≤ ∑ s ∈ range (t + 1), patTie σ' s := sum_nonneg fun s _ ↦ pat_tie_nonneg hσ' s
    linarith
  rw [mul_sum, pat_evalPay]
  calc ∑ t ∈ range N, Dates.survOwn (σ 0) N * θ t
      ≤ ∑ t ∈ range N, θ t * stagePay patGame σ' t 1 :=
        sum_le_sum fun t ht ↦ by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hst t ht) (hθ.1 t)
    _ ≤ ∑' t, θ t * stagePay patGame σ' t 1 :=
        (pat_eval_summable hθ hσ' 1).sum_le_tsum _
          fun t _ ↦ mul_nonneg (hθ.1 t) (pat_stage_nonneg hσ' 1 t)

/-- Quit with probability one half at date `0`, then wait. -/
noncomputable def patHalf : ℕ → ℝ := fun s ↦ if s = 0 then 1 / 2 else 0

lemma pat_half_valid : ∀ s, 0 ≤ patHalf s ∧ patHalf s ≤ 1 := fun s ↦ by
  unfold patHalf; split_ifs <;> norm_num

/-- Player `0` guarantees one half: exactly one player quits at date `0` with
probability one half. -/
lemma pat_eval_half (hθ : IsWeights θ) {σ : Profile 2} (hσ : IsProfile σ) :
    1 / 2 ≤ evalPay patGame θ (deviate σ 0 patHalf) 0 := by
  set σ' := deviate σ 0 patHalf
  have hσ' : IsProfile σ' := pat_dev_valid hσ 0 pat_half_valid
  have e0 : σ' 0 = patHalf := pat_dev00 σ _
  have e1 : σ' 1 = σ 1 := pat_dev01 σ _
  have hst : ∀ t, 1 / 2 ≤ stagePay patGame σ' t 0 := by
    intro t
    rw [pat_stage_zero]
    have hnn : ∀ s ∈ range (t + 1),
        0 ≤ Sem.survTo σ' s * (σ' 0 s * (1 - σ' 1 s) + (1 - σ' 0 s) * σ' 1 s) := by
      intro s _
      refine mul_nonneg (Sem.survTo_nonneg hσ' s) ?_
      have h0 := hσ' 0 s
      have h1 := hσ' 1 s
      exact add_nonneg (mul_nonneg h0.1 (by linarith)) (mul_nonneg (by linarith) h1.1)
    refine le_trans ?_ (single_le_sum hnn (mem_range.2 (Nat.succ_pos t)))
    rw [Sem.survTo_zero, e0, e1, show patHalf 0 = 1 / 2 from if_pos rfl]
    linarith
  have hs := (hθ.2.mul_right (1 / 2 : ℝ))
  rw [one_mul] at hs
  rw [pat_evalPay, ← hs.tsum_eq]
  exact Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hst t) (hθ.1 t))
    hs.summable (pat_eval_summable hθ hσ' 0)

/-- Player `0` quitting at date `t` loses at most the weight of the first `t`
stages and the probability of a tie at `t`. -/
lemma pat_eval_quit0 (hθ : IsWeights θ) {σ : Profile 2} (hσ : IsProfile σ) (t : ℕ) :
    1 - patLaw (σ 1) t - ∑ u ∈ range t, θ u ≤
      evalPay patGame θ (deviate σ 0 (patQuitAt t)) 0 := by
  set σ' := deviate σ 0 (patQuitAt t)
  have hσ' : IsProfile σ' := pat_dev_valid hσ 0 (pat_quitAt_valid t)
  have e0 : σ' 0 = patQuitAt t := pat_dev00 σ _
  have e1 : σ' 1 = σ 1 := pat_dev01 σ _
  set q := patLaw (σ 1) t
  have hq : 0 ≤ q := pat_law_nonneg (hσ 1) t
  have hS : ∀ u, Sem.survTo σ' u = Dates.survOwn (patQuitAt t) u * Dates.survOwn (σ 1) u := by
    intro u; rw [pat_survTo, e0, e1]
  -- the stage payoff of player 1 from date `t` on
  have hlate : ∀ u, t ≤ u → stagePay patGame σ' u 1 = q := by
    intro u hu
    rw [pat_stage_one, hS (u + 1), pat_own_quitAt_gt (by omega), zero_mul, add_zero,
      sum_eq_single t]
    · rw [patTie, hS, pat_own_quitAt_le le_rfl, e0, e1]
      simp only [q, patLaw, patQuitAt, ↓reduceIte]; ring
    · intro s _ hs
      rw [patTie, e0]
      simp [patQuitAt, hs]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  set g : ℕ → ℝ := fun u ↦ (1 - q) - (if u < t then 1 else 0)
  have hg : ∀ u, g u ≤ stagePay patGame σ' u 0 := by
    intro u
    by_cases hu : u < t
    · simp only [g, if_pos hu]
      linarith [pat_stage_zero_nonneg hσ' u]
    · simp only [g, if_neg hu, sub_zero]
      linarith [pat_stage_sum σ' u, hlate u (not_lt.1 hu)]
  have h1 : HasSum (fun u ↦ θ u * (1 - q)) (1 * (1 - q)) := hθ.2.mul_right _
  have h2 : HasSum (fun u ↦ θ u * (if u < t then 1 else 0))
      (∑ u ∈ range t, θ u * (if u < t then 1 else 0)) :=
    hasSum_sum_of_ne_finset_zero fun u hu ↦ by
      rw [mem_range] at hu; simp [hu]
  have h3 : ∑ u ∈ range t, θ u * (if u < t then 1 else 0) = ∑ u ∈ range t, θ u :=
    sum_congr rfl fun u hu ↦ by simp [mem_range.1 hu]
  rw [h3] at h2
  have h4 : HasSum (fun u ↦ θ u * g u) (1 - q - ∑ u ∈ range t, θ u) := by
    have hfun : (fun u ↦ θ u * g u) =
        fun u ↦ θ u * (1 - q) - θ u * (if u < t then 1 else 0) := by
      funext u; simp only [g]; ring
    have := h1.sub h2
    rw [one_mul] at this
    rw [hfun]
    exact this
  rw [pat_evalPay, ← h4.tsum_eq]
  exact Summable.tsum_le_tsum (fun u ↦ mul_le_mul_of_nonneg_left (hg u) (hθ.1 u))
    h4.summable (pat_eval_summable hθ hσ' 0)

/-! ### The common argument -/

/-- The core of `thm:patience` for weights `θ` bounded by `w` whose first `8m`
weights carry at least `2mw` as soon as they carry at most `3/4`. -/
theorem pat_core {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) {σ : Profile 2} (hσ : IsProfile σ)
    (h1 : IsEpsEq patGame ε σ) (hθ : IsWeights θ) (h2 : IsEpsEqEval patGame θ ε σ)
    {w : ℝ} (hw : ∀ t, θ t ≤ w)
    (hD : ∑ t ∈ range (8 * ⌊1 / (64 * ε)⌋₊), θ t ≤ 3 / 4 →
      2 * (⌊1 / (64 * ε)⌋₊ : ℝ) * w ≤ ∑ t ∈ range (8 * ⌊1 / (64 * ε)⌋₊), θ t) :
    w ≤ 2 / ⌊1 / (64 * ε)⌋₊ * (2 * ε + 1 / ⌊1 / (64 * ε)⌋₊) := by
  set m := ⌊1 / (64 * ε)⌋₊ with hm_def
  have hw0 : 0 ≤ w := (hθ.1 0).trans (hw 0)
  have hm1 : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  have hmpos : 0 < m := hm1
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm64 : (m : ℝ) * (64 * ε) ≤ 1 := by
    have := Nat.floor_le (show 0 ≤ 1 / (64 * ε) by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  -- Step 1: in the original game player `0` earns at least `1 - ε`.
  have hP0 : 1 - ε ≤ payoff patGame σ 0 := by
    by_contra hlt
    push Not at hlt
    set δ := 1 - ε - payoff patGame σ 0
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNR : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hNpos : 0 < N := by exact_mod_cast hNR
    obtain ⟨t, -, ht⟩ := pat_exists_law_le (hσ 1) hNpos
    have h := h1 0 (patQuitAt t) (pat_quitAt_valid t)
    rw [pat_payoff_quit0 hσ t] at h
    have hNδ : 1 / (N : ℝ) < δ := by
      rw [div_lt_iff₀ hNR]
      rw [div_lt_iff₀ hδ] at hN
      linarith
    simp only [δ] at hNδ
    linarith
  have hP1 : payoff patGame σ 1 ≤ ε := by linarith [pat_payoff_sum hσ]
  -- Step 2: player `0` stops at each fixed date with probability at most `2ε`.
  have hq0 : ∀ t, patLaw (σ 0) t ≤ 2 * ε := fun t ↦ by
    have := h1 1 (patQuitAt t) (pat_quitAt_valid t)
    linarith [pat_payoff_quit1 hσ t]
  have hA : 3 / 4 ≤ Dates.survOwn (σ 0) (8 * m) := by
    have hs := pat_sum_law (σ 0) (8 * m)
    have : ∑ t ∈ range (8 * m), patLaw (σ 0) t ≤ ∑ t ∈ range (8 * m), 2 * ε :=
      sum_le_sum fun t _ ↦ hq0 t
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    nlinarith
  -- Step 3: waiting, and player `0`'s guarantee of one half.
  set D := ∑ t ∈ range (8 * m), θ t
  set v := evalPay patGame θ σ 1
  have hD0 : 0 ≤ D := sum_nonneg fun t _ ↦ hθ.1 t
  have hwait := h2 1 (fun _ ↦ 0) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hc := pat_eval_wait hθ hσ (8 * m)
  have hv_low : 3 / 4 * D - ε ≤ v := by nlinarith
  have hhalf := h2 0 patHalf pat_half_valid
  have hd := pat_eval_half hθ hσ
  have hsum := pat_eval_sum hθ hσ
  have hv_up : v ≤ 1 / 2 + ε := by linarith
  have hDw := hD (by linarith)
  -- Step 4: stopping earlier.
  obtain ⟨t, htm, ht⟩ := pat_exists_law_le (hσ 1) hmpos
  have hf := pat_eval_quit0 hθ hσ t
  have hq := h2 0 (patQuitAt t) (pat_quitAt_valid t)
  have hpre : ∑ u ∈ range t, θ u ≤ m * w :=
    calc ∑ u ∈ range t, θ u ≤ ∑ u ∈ range t, w := sum_le_sum fun u _ ↦ hw u
      _ = t * w := by simp
      _ ≤ m * w := mul_le_mul_of_nonneg_right (by exact_mod_cast htm.le) hw0
  have hv2 : v ≤ m * w + 1 / m + ε := by linarith
  have hkey : (m : ℝ) * w ≤ 2 * (2 * ε + 1 / m) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Averages and geometric weights -/

lemma pat_avg_sum_range {T : ℕ} (hT : 0 < T) : ∑ t ∈ range T, avgWeights T t = 1 := by
  rw [sum_congr rfl fun t ht ↦ (show avgWeights T t = 1 / T from if_pos (mem_range.1 ht)),
    sum_const, card_range, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hT.ne')]

lemma pat_avg_isWeights {T : ℕ} (hT : 0 < T) : IsWeights (avgWeights T) := by
  refine ⟨fun t ↦ by unfold avgWeights; split_ifs <;> positivity, ?_⟩
  have h : HasSum (avgWeights T) (∑ t ∈ range T, avgWeights T t) :=
    hasSum_sum_of_ne_finset_zero fun t ht ↦ by
    rw [mem_range] at ht; simp [avgWeights, ht]
  rwa [pat_avg_sum_range hT] at h

lemma pat_geo_isWeights {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1) :
    IsWeights (geoWeights lam) := by
  refine ⟨fun t ↦ mul_nonneg hl0.le (pow_nonneg (sub_nonneg.2 hl1) t), ?_⟩
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.2 hl1) (by linarith : 1 - lam < 1)).mul_left lam
  rw [sub_sub_cancel, mul_inv_cancel₀ hl0.ne'] at h
  exact h

lemma pat_geo_sum (lam : ℝ) (N : ℕ) : ∑ t ∈ range N, geoWeights lam t = 1 - (1 - lam) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, geoWeights, pow_succ]; ring

/-- `thm:patience` for a `T`-stage average. -/
theorem patience_avg {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) {σ : Profile 2} (hσ : IsProfile σ)
    (h1 : IsEpsEq patGame ε σ) {T : ℕ} (hT : 0 < T) (h2 : IsEpsEqEval patGame (avgWeights T) ε σ) :
    (1 / T : ℝ) ≤ 2 / ⌊1 / (64 * ε)⌋₊ * (2 * ε + 1 / ⌊1 / (64 * ε)⌋₊) := by
  have hθ := pat_avg_isWeights hT
  refine pat_core hε0 hε hσ h1 hθ h2 (fun t ↦ ?_) fun hD ↦ ?_
  · unfold avgWeights; split_ifs
    · exact le_rfl
    · positivity
  · set m := ⌊1 / (64 * ε)⌋₊
    by_cases hT8 : 8 * m < T
    · rw [sum_congr rfl fun t ht ↦ (show avgWeights T t = 1 / T from
        if_pos ((mem_range.1 ht).trans hT8)), sum_const, card_range, nsmul_eq_mul]
      have : (0 : ℝ) ≤ m * (1 / T) := by positivity
      push_cast
      linarith
    · exfalso
      have hsub : range T ⊆ range (8 * m) := fun x hx ↦
        mem_range.2 ((mem_range.1 hx).trans_le (not_lt.1 hT8))
      have := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hθ.1 t
      rw [pat_avg_sum_range hT] at this
      linarith

/-- `thm:patience` for geometric weights. -/
theorem patience_geo {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 64) {σ : Profile 2} (hσ : IsProfile σ)
    (h1 : IsEpsEq patGame ε σ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1)
    (h2 : IsEpsEqEval patGame (geoWeights lam) ε σ) :
    lam ≤ 2 / ⌊1 / (64 * ε)⌋₊ * (2 * ε + 1 / ⌊1 / (64 * ε)⌋₊) := by
  have hθ := pat_geo_isWeights hl0 hl1
  have hb0 : 0 ≤ 1 - lam := sub_nonneg.2 hl1
  have hb1 : 1 - lam ≤ 1 := by linarith
  refine pat_core hε0 hε hσ h1 hθ h2
    (fun t ↦ mul_le_of_le_one_right hl0.le (pow_le_one₀ hb0 hb1)) fun hD ↦ ?_
  set m := ⌊1 / (64 * ε)⌋₊
  rw [pat_geo_sum] at hD ⊢
  have hpow : 1 / 4 ≤ (1 - lam) ^ (8 * m) := by linarith
  have hterm : ∀ t ∈ range (8 * m), lam / 4 ≤ geoWeights lam t := by
    intro t ht
    have := pow_le_pow_of_le_one hb0 hb1 (mem_range.1 ht).le
    rw [geoWeights]
    nlinarith
  have := card_nsmul_le_sum (range (8 * m)) (geoWeights lam) (lam / 4) hterm
  rw [card_range, nsmul_eq_mul, pat_geo_sum] at this
  push_cast at this
  linarith

/-! ### A stationary profile -/

/-- Player `0` quits with probability `ε` at each date; player `1` waits forever. -/
def patStat (ε : ℝ) : Profile 2 := fun i _ ↦ if i = 0 then ε else 0

lemma pat_stat0 (ε : ℝ) : patStat ε 0 = fun _ ↦ ε := by
  funext t; simp [patStat]

lemma pat_stat1 (ε : ℝ) : patStat ε 1 = fun _ ↦ 0 := by
  funext t; simp [patStat]

lemma pat_stat_valid {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsProfile (patStat ε) := by
  intro i t
  unfold patStat
  split_ifs
  · exact ⟨hε0, hε1⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- A profile in which player `0` quits with probability `ε` at each date. -/
lemma pat_stat_survTo {σ : Profile 2} {ε : ℝ} (h0 : σ 0 = fun _ ↦ ε) (t : ℕ) :
    Sem.survTo σ t = (1 - ε) ^ t * Dates.survOwn (σ 1) t := by
  rw [pat_survTo, h0, pat_own_const]

lemma pat_stat_survInf {σ : Profile 2} (hσ : IsProfile σ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : σ 0 = fun _ ↦ ε) : Sem.survInf σ = 0 := by
  refine le_antisymm ?_ (Sem.survInf_nonneg hσ)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hε1) (by linarith : 1 - ε < 1)
  refine ge_of_tendsto' hlim fun t ↦ (ciInf_le (Sem.survTo_bdd hσ) t).trans ?_
  rw [pat_stat_survTo h0]
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hε1) t)
    (((pat_own_anti (hσ 1)) (Nat.zero_le t)).trans (by simp [Dates.survOwn]))

lemma pat_stat_tie_sum {σ : Profile 2} (hσ : IsProfile σ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : σ 0 = fun _ ↦ ε) (N : ℕ) : ∑ s ∈ range N, patTie σ s ≤ ε := by
  calc ∑ s ∈ range N, patTie σ s ≤ ∑ s ∈ range N, ε * patLaw (σ 1) s := by
        refine sum_le_sum fun s _ ↦ ?_
        rw [patTie, pat_stat_survTo h0, h0, patLaw]
        have hX : 0 ≤ Dates.survOwn (σ 1) s * (ε * σ 1 s) :=
          mul_nonneg (Dates.survOwn_nonneg (hσ 1) s) (mul_nonneg hε0.le (hσ 1 s).1)
        have hp : (1 - ε) ^ s ≤ 1 := pow_le_one₀ (sub_nonneg.2 hε1) (by linarith)
        calc (1 - ε) ^ s * Dates.survOwn (σ 1) s * (ε * σ 1 s)
            = (1 - ε) ^ s * (Dates.survOwn (σ 1) s * (ε * σ 1 s)) := by ring
          _ ≤ Dates.survOwn (σ 1) s * (ε * σ 1 s) := mul_le_of_le_one_left hX hp
          _ = ε * (σ 1 s * Dates.survOwn (σ 1) s) := by ring
    _ = ε * (1 - Dates.survOwn (σ 1) N) := by rw [← mul_sum, pat_sum_law]
    _ ≤ ε := by nlinarith [Dates.survOwn_nonneg (hσ 1) N]

lemma pat_stat_payoff_one {σ : Profile 2} (hσ : IsProfile σ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (h0 : σ 0 = fun _ ↦ ε) : payoff patGame σ 1 ≤ ε := by
  rw [pat_payoff_one hσ, pat_stat_survInf hσ hε0 hε1 h0, add_zero]
  exact Real.tsum_le_of_sum_range_le (fun t ↦ pat_tie_nonneg hσ t)
    (pat_stat_tie_sum hσ hε0 hε1 h0)

/-- Player `1`'s stage payoff exceeds the survival of player `0` by at most `ε`. -/
lemma pat_stat_stage_one {σ : Profile 2} (hσ : IsProfile σ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : σ 0 = fun _ ↦ ε) (t : ℕ) : stagePay patGame σ t 1 ≤ ε + (1 - ε) ^ (t + 1) := by
  rw [pat_stage_one, pat_stat_survTo h0]
  have h1 := pat_stat_tie_sum hσ hε0 hε1 h0 (t + 1)
  have h2 : Dates.survOwn (σ 1) (t + 1) ≤ 1 :=
    ((pat_own_anti (hσ 1)) (Nat.zero_le _)).trans (by simp [Dates.survOwn])
  have h3 := mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hε1) (t + 1)) h2
  linarith

/-- `thm:patience`, converse: one stationary profile is an `ε`-equilibrium in
the original game and under every evaluation with weights at most `ε²`. -/
theorem patience_stationary {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ σ : Profile 2, IsProfile σ ∧ (∀ i t, σ i (t + 1) = σ i t) ∧ IsEpsEq patGame ε σ ∧
      ∀ θ, IsWeights θ → (∀ t, θ t ≤ ε ^ 2) → IsEpsEqEval patGame θ ε σ := by
  set σ := patStat ε
  have hσ : IsProfile σ := pat_stat_valid hε0.le hε1
  have h0 : σ 0 = fun _ ↦ ε := pat_stat0 ε
  have h1 : σ 1 = fun _ ↦ 0 := pat_stat1 ε
  have hP1 := pat_stat_payoff_one hσ hε0 hε1 h0
  have hP1' := pat_payoff_one_nonneg hσ
  have hsum := pat_payoff_sum hσ
  refine ⟨σ, hσ, fun i t ↦ rfl, fun i τ hτ ↦ ?_, fun θ hθ hθε i τ hτ ↦ ?_⟩
  · have hσ' := pat_dev_valid hσ i hτ
    rcases pat_fin2 i with rfl | rfl
    · linarith [pat_payoff_sum hσ', pat_payoff_one_nonneg hσ']
    · have := pat_stat_payoff_one hσ' hε0 hε1 (by rw [pat_dev10, h0])
      linarith
  · have hσ' := pat_dev_valid hσ i hτ
    have hb0 : 0 ≤ 1 - ε := sub_nonneg.2 hε1
    have hb1 : 1 - ε < 1 := by linarith
    -- player 1's stage payoff under `σ` is `(1 - ε)^(t+1)`
    have hst : ∀ t, stagePay patGame σ t 1 = (1 - ε) ^ (t + 1) := by
      intro t
      rw [pat_stage_one, pat_stat_survTo h0, h1, pat_own_zero, mul_one,
        sum_eq_zero fun s _ ↦ by simp [patTie, h1], zero_add]
    rcases pat_fin2 i with rfl | rfl
    · -- player 0 gains nothing: its evaluated payoff under `σ` is at least `1 - ε`
      have hg : Summable fun t : ℕ ↦ ε ^ 2 * (1 - ε) ^ t :=
        (summable_geometric_of_lt_one hb0 hb1).mul_left _
      have hv : evalPay patGame θ σ 1 ≤ ε := by
        rw [pat_evalPay]
        calc ∑' t, θ t * stagePay patGame σ t 1 ≤ ∑' t : ℕ, ε ^ 2 * (1 - ε) ^ t := by
              refine Summable.tsum_le_tsum (fun t ↦ ?_) (pat_eval_summable hθ hσ 1) hg
              rw [hst]
              exact mul_le_mul (hθε t) (pow_le_pow_of_le_one hb0 hb1.le (Nat.le_succ t))
                (pow_nonneg hb0 _) (sq_nonneg ε)
          _ = ε := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hb0 hb1, sub_sub_cancel, pow_two,
                mul_assoc, mul_inv_cancel₀ hε0.ne', mul_one]
      linarith [pat_eval_sum hθ hσ, pat_eval_le_one hθ hσ' 0]
    · -- player 1 gains at most the tie mass, which is at most `ε`
      have hle : ∀ t, stagePay patGame (deviate σ 1 τ) t 1 ≤ stagePay patGame σ t 1 + ε := by
        intro t
        rw [hst]
        linarith [pat_stat_stage_one hσ' hε0 hε1 (by rw [pat_dev10, h0]) t]
      rw [pat_evalPay, pat_evalPay]
      have hs2 : Summable fun t ↦ θ t * (stagePay patGame σ t 1 + ε) := by
        simp only [mul_add]
        exact (pat_eval_summable hθ hσ 1).add (hθ.2.summable.mul_right ε)
      calc ∑' t, θ t * stagePay patGame (deviate σ 1 τ) t 1
          ≤ ∑' t, θ t * (stagePay patGame σ t 1 + ε) :=
            Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_left (hle t) (hθ.1 t))
              (pat_eval_summable hθ hσ' 1) hs2
        _ = ∑' t, θ t * stagePay patGame σ t 1 + ε := by
            simp only [mul_add]
            rw [(pat_eval_summable hθ hσ 1).tsum_add (hθ.2.summable.mul_right ε), tsum_mul_right,
              hθ.2.tsum_eq, one_mul]

end Sublevel
