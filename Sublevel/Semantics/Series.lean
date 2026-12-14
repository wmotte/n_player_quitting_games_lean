import Sublevel.Concrete.Algebra

/-!
# Payoff series of a behavioural profile

The definitions `rates`, `survTo`, `survInf` and `payoff` repeat, verbatim,
those of `Sublevel/Game.lean` in the namespace `Sublevel.Sem`, because
`Game.lean` imports this module. `Game.lean` identifies the two copies by
`rfl`.

For a profile with quit probabilities in `[0, 1]` the masses
`survTo σ t * (1 - π_t)` of the dates and the mass `survInf σ` of perpetual
continuation sum to one (`hasSum_mass`). This makes every payoff series
summable (`summable_term`), the payoff affine in each row of the table
(`payoff_affine`) and monotone in it (`payoff_mono`). Prepending one date at
rates `p` gives `out r p` of the old payoff (`payoff_cons`).
-/

namespace Sublevel.Sem

open Finset Filter Topology Function Sublevel.Concrete

variable {n : ℕ}

/-- The rate vector of date `t` (as in `Game.lean`). -/
def rates (σ : Fin n → ℕ → ℝ) (t : ℕ) : E n := fun i ↦ σ i t

/-- Probability that nobody quits before date `t` (as in `Game.lean`). -/
def survTo (σ : Fin n → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ s ∈ range t, ∏ i, (1 - σ i s)

/-- Probability that nobody ever quits (as in `Game.lean`). -/
noncomputable def survInf (σ : Fin n → ℕ → ℝ) : ℝ := ⨅ t, survTo σ t

/-- Expected payoff vector (as in `Game.lean`). -/
noncomputable def payoff (r : Finset (Fin n) → E n) (σ : Fin n → ℕ → ℝ) : E n :=
  (∑' t, survTo σ t •
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob (rates σ t) S • r S)
    + survInf σ • r ∅

/-- All quit probabilities lie in `[0, 1]` (as `IsProfile` in `Game.lean`). -/
def Valid (σ : Fin n → ℕ → ℝ) : Prop := ∀ i t, 0 ≤ σ i t ∧ σ i t ≤ 1

/-- Player `i`'s payoff from the stops of one date at rates `p`, without
continuation. -/
def stop (r : Finset (Fin n) → E n) (p : E n) (i : Fin n) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob p S * r S i

variable (r : Finset (Fin n) → E n)

lemma stop_eq_out (p : E n) (i : Fin n) : stop r p i = out r p 0 i := by
  rw [stop, out_apply, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  by_cases h : S = ∅ <;> simp [h]

lemma out_eq_stop (p D : E n) (i : Fin n) : out r p D i = stop r p i + prob p ∅ * D i := by
  have h := congrFun (out_D r p D) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h, stop_eq_out]

lemma sum_prob_ne (p : E n) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob p S = 1 - prob p ∅ := by
  rw [filter_ne', sum_erase_eq_sub (mem_univ _), sum_prob]

lemma stop_affine {r' : Finset (Fin n) → E n} {i : Fin n} {M k : ℝ}
    (h : ∀ S, r S i = M * r' S i + k) (p : E n) :
    stop r p i = M * stop r' p i + k * (1 - prob p ∅) := by
  simp only [stop, h, mul_add, sum_add_distrib, mul_sum]
  rw [← sum_prob_ne p, mul_sum]
  congr 1
  · exact sum_congr rfl fun S _ ↦ by ring
  · exact sum_congr rfl fun S _ ↦ by ring

lemma stop_mono {r' : Finset (Fin n) → E n} {i : Fin n} (h : ∀ S, r S i ≤ r' S i) {p : E n}
    (hp : IsRate p) : stop r p i ≤ stop r' p i :=
  sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (h S) (prob_nonneg hp S)

lemma abs_stop_le {p : E n} (hp : IsRate p) (i : Fin n) :
    |stop r p i| ≤ (∑ S, |r S i|) * (1 - prob p ∅) := by
  rw [← sum_prob_ne p, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (prob_nonneg hp S), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (f := fun T ↦ |r T i|) (fun T _ ↦ abs_nonneg _) (mem_univ S))
    (prob_nonneg hp S)

/-! ### Survival -/

variable {σ : Fin n → ℕ → ℝ}

lemma isRate_rates (hσ : Valid σ) (t : ℕ) : IsRate (rates σ t) := fun i ↦ hσ i t

lemma prod_eq_prob (σ : Fin n → ℕ → ℝ) (t : ℕ) : ∏ i, (1 - σ i t) = prob (rates σ t) ∅ := by
  simp [prob, rates]

lemma survTo_zero (σ : Fin n → ℕ → ℝ) : survTo σ 0 = 1 := by simp [survTo]

lemma survTo_succ (σ : Fin n → ℕ → ℝ) (t : ℕ) :
    survTo σ (t + 1) = survTo σ t * prob (rates σ t) ∅ := by
  rw [survTo, prod_range_succ, prod_eq_prob]; rfl

lemma survTo_nonneg (hσ : Valid σ) (t : ℕ) : 0 ≤ survTo σ t := by
  induction t with
  | zero => rw [survTo_zero]; exact zero_le_one
  | succ t ih => rw [survTo_succ]; exact mul_nonneg ih (prob_nonneg (isRate_rates hσ t) ∅)

lemma survTo_succ_le (hσ : Valid σ) (t : ℕ) : survTo σ (t + 1) ≤ survTo σ t := by
  rw [survTo_succ]
  exact mul_le_of_le_one_right (survTo_nonneg hσ t) (prob_le_one (isRate_rates hσ t) ∅)

lemma survTo_anti (hσ : Valid σ) : Antitone (survTo σ) :=
  antitone_nat_of_succ_le (survTo_succ_le hσ)

lemma survTo_bdd (hσ : Valid σ) : BddBelow (Set.range (survTo σ)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact survTo_nonneg hσ t⟩

lemma tendsto_survTo (hσ : Valid σ) : Tendsto (survTo σ) atTop (𝓝 (survInf σ)) :=
  tendsto_atTop_ciInf (survTo_anti hσ) (survTo_bdd hσ)

lemma survInf_nonneg (hσ : Valid σ) : 0 ≤ survInf σ :=
  le_ciInf fun t ↦ survTo_nonneg hσ t

lemma survInf_le_one (hσ : Valid σ) : survInf σ ≤ 1 :=
  (ciInf_le (survTo_bdd hσ) 0).trans (survTo_zero σ).le

/-- The masses of the dates and of perpetual continuation sum to one. -/
lemma hasSum_mass (hσ : Valid σ) :
    HasSum (fun t ↦ survTo σ t * (1 - prob (rates σ t) ∅)) (1 - survInf σ) := by
  have hnn : ∀ t, 0 ≤ survTo σ t * (1 - prob (rates σ t) ∅) := fun t ↦
    mul_nonneg (survTo_nonneg hσ t) (sub_nonneg.2 (prob_le_one (isRate_rates hσ t) ∅))
  refine (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 ?_
  have hsum : ∀ T, ∑ t ∈ range T, survTo σ t * (1 - prob (rates σ t) ∅) = 1 - survTo σ T := by
    intro T
    have : ∀ t, survTo σ t * (1 - prob (rates σ t) ∅) = survTo σ t - survTo σ (t + 1) := by
      intro t; rw [survTo_succ]; ring
    simp_rw [this]
    rw [sum_range_sub', survTo_zero]
  simp_rw [hsum]
  exact (tendsto_survTo hσ).const_sub 1

lemma summable_term (hσ : Valid σ) (i : Fin n) :
    Summable fun t ↦ survTo σ t * stop r (rates σ t) i := by
  refine Summable.of_norm_bounded ((hasSum_mass hσ).summable.mul_left (∑ S, |r S i|)) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (survTo_nonneg hσ t)]
  calc survTo σ t * |stop r (rates σ t) i|
      ≤ survTo σ t * ((∑ S, |r S i|) * (1 - prob (rates σ t) ∅)) :=
        mul_le_mul_of_nonneg_left (abs_stop_le r (isRate_rates hσ t) i) (survTo_nonneg hσ t)
    _ = (∑ S, |r S i|) * (survTo σ t * (1 - prob (rates σ t) ∅)) := by ring

lemma term_apply (σ : Fin n → ℕ → ℝ) (t : ℕ) (i : Fin n) :
    (survTo σ t • ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
      prob (rates σ t) S • r S) i = survTo σ t * stop r (rates σ t) i := by
  simp [stop, Finset.sum_apply, smul_eq_mul]

lemma payoff_apply (hσ : Valid σ) (i : Fin n) :
    payoff r σ i = ∑' t, survTo σ t * stop r (rates σ t) i + survInf σ * r ∅ i := by
  have hs : Summable fun t ↦ survTo σ t •
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob (rates σ t) S • r S :=
    Pi.summable.2 fun i ↦ by simpa only [term_apply] using summable_term r hσ i
  rw [payoff, Pi.add_apply, tsum_apply hs, Pi.smul_apply, smul_eq_mul]
  simp only [term_apply]

/-- The payoff is affine in each row of the table. -/
lemma payoff_affine (hσ : Valid σ) {r' : Finset (Fin n) → E n} {i : Fin n} {M k : ℝ}
    (h : ∀ S, r S i = M * r' S i + k) : payoff r σ i = M * payoff r' σ i + k := by
  rw [payoff_apply r hσ, payoff_apply r' hσ]
  have ht : ∀ t, survTo σ t * stop r (rates σ t) i =
      M * (survTo σ t * stop r' (rates σ t) i) + k * (survTo σ t * (1 - prob (rates σ t) ∅)) := by
    intro t; rw [stop_affine r h]; ring
  simp_rw [ht]
  rw [Summable.tsum_add ((summable_term r' hσ i).mul_left M) ((hasSum_mass hσ).summable.mul_left k),
    tsum_mul_left, tsum_mul_left, (hasSum_mass hσ).tsum_eq, h ∅]
  ring

lemma payoff_mono (hσ : Valid σ) {r' : Finset (Fin n) → E n} {i : Fin n}
    (h : ∀ S, r S i ≤ r' S i) : payoff r σ i ≤ payoff r' σ i := by
  rw [payoff_apply r hσ, payoff_apply r' hσ]
  refine add_le_add (Summable.tsum_le_tsum (fun t ↦ ?_) (summable_term r hσ i)
    (summable_term r' hσ i)) (mul_le_mul_of_nonneg_left (h ∅) (survInf_nonneg hσ))
  exact mul_le_mul_of_nonneg_left (stop_mono r h (isRate_rates hσ t)) (survTo_nonneg hσ t)

lemma payoff_const (hσ : Valid σ) {i : Fin n} {k : ℝ} (h : ∀ S, r S i = k) :
    payoff r σ i = k := by
  rw [payoff_affine r hσ (r' := r) (M := 0) (k := k) (fun S ↦ by rw [h S]; ring)]; ring

lemma abs_payoff_le (hσ : Valid σ) {i : Fin n} (hb : ∀ S, |r S i| ≤ 1) : |payoff r σ i| ≤ 1 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have := payoff_mono (fun _ _ ↦ -1) hσ (r' := r) (i := i) fun S ↦ (abs_le.1 (hb S)).1
    rwa [payoff_const (fun _ _ ↦ (-1 : ℝ)) hσ (i := i) (k := -1) fun _ ↦ rfl] at this
  · have := payoff_mono r hσ (r' := fun _ _ ↦ 1) (i := i) fun S ↦ (abs_le.1 (hb S)).2
    rwa [payoff_const (fun _ _ ↦ (1 : ℝ)) hσ (i := i) (k := 1) fun _ ↦ rfl] at this

/-! ### Prepending one date -/

/-- The profile that plays `p` at date `0` and then `σ` shifted by one date. -/
def cons (p : E n) (σ : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ
  | i, 0 => p i
  | i, t + 1 => σ i t

lemma valid_cons {p : E n} (hp : IsRate p) (hσ : Valid σ) : Valid (cons p σ) := by
  intro i t
  cases t with
  | zero => exact hp i
  | succ t => exact hσ i t

lemma rates_cons_zero (p : E n) (σ : Fin n → ℕ → ℝ) : rates (cons p σ) 0 = p := rfl

lemma rates_cons_succ (p : E n) (σ : Fin n → ℕ → ℝ) (t : ℕ) :
    rates (cons p σ) (t + 1) = rates σ t := rfl

lemma survTo_cons_succ (p : E n) (σ : Fin n → ℕ → ℝ) (t : ℕ) :
    survTo (cons p σ) (t + 1) = prob p ∅ * survTo σ t := by
  rw [survTo, prod_range_succ', mul_comm, prod_eq_prob, rates_cons_zero]
  rfl

lemma survInf_cons {p : E n} (hp : IsRate p) (hσ : Valid σ) :
    survInf (cons p σ) = prob p ∅ * survInf σ := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 (tendsto_survTo (valid_cons hp hσ))
  simp_rw [survTo_cons_succ] at h1
  exact tendsto_nhds_unique h1 ((tendsto_survTo hσ).const_mul _)

/-- Equation (1), first half: the payoff after prepending one date. -/
lemma payoff_cons {p : E n} (hp : IsRate p) (hσ : Valid σ) (i : Fin n) :
    payoff r (cons p σ) i = out r p (payoff r σ) i := by
  rw [payoff_apply r (valid_cons hp hσ), (summable_term r (valid_cons hp hσ) i).tsum_eq_zero_add]
  simp only [survTo_cons_succ, survTo_zero, rates_cons_succ, rates_cons_zero, one_mul, mul_assoc]
  rw [tsum_mul_left, survInf_cons hp hσ, out_eq_stop, payoff_apply r hσ]
  ring

end Sublevel.Sem
