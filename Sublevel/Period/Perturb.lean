import Sublevel.Semantics.Series

/-!
# Payoffs under perturbed quit probabilities

Two profiles that differ little at the first `K` dates give nearby payoffs.
For one date, changing a single rate `p j` to `x` moves the law of the
quitting coalition by `|p j - x|` on the coalitions containing `j` and on
those without it, so the total variation is at most `2 * |p j - x|`
(`sum_abs_prob_update_le`). Changing the coordinates one at a time gives
`sum_abs_prob_sub_le`.

For profiles, peel off the first date with `payoff_eq_out` and induct on the
number `K` of dates compared. Whatever remains after date `K` costs at most
`2 * M * survTo σ K` (`abs_payoff_sub_le'`). When `σ` has stopped for sure
by date `K`, that term vanishes (`abs_payoff_sub_le`).
-/

namespace Sublevel.Sem

open Finset Function Sublevel.Concrete

variable {n : ℕ}

/-! ### One date -/

/-- Changing one rate moves the law of the quitting coalition by at most twice
the change. -/
lemma sum_abs_prob_update_le {p : E n} (hp : IsRate p) (j : Fin n) (x : ℝ) :
    ∑ S, |prob p S - prob (update p j x) S| ≤ 2 * |p j - x| := by
  have h1 := isRate_update hp j zero_le_one le_rfl
  have h0 := isRate_update hp j le_rfl zero_le_one
  have key : ∀ S, prob p S - prob (update p j x) S =
      (p j - x) * (prob (update p j 1) S - prob (update p j 0) S) := by
    intro S
    rw [prob_lin p S j, prob_lin (update p j x) S j, update_idem, update_idem, update_self]
    ring
  calc ∑ S, |prob p S - prob (update p j x) S|
      ≤ ∑ S, |p j - x| * (prob (update p j 1) S + prob (update p j 0) S) := by
        refine sum_le_sum fun S _ ↦ ?_
        rw [key, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_sub_le_iff]
        constructor <;> linarith [prob_nonneg h1 S, prob_nonneg h0 S]
    _ = 2 * |p j - x| := by
        rw [← mul_sum, sum_add_distrib, sum_prob, sum_prob]; ring

/-- The rates `q` on the coordinates in `A` and `p` elsewhere. -/
def mixRate (p q : E n) (A : Finset (Fin n)) : E n := fun k ↦ if k ∈ A then q k else p k

/-- Total variation of the one-date laws against the `ℓ¹` distance of the rates. -/
lemma sum_abs_prob_sub_le {p q : E n} (hp : IsRate p) (hq : IsRate q) :
    ∑ S, |prob p S - prob q S| ≤ 2 * ∑ j, |p j - q j| := by
  have hr : ∀ A, IsRate (mixRate p q A) := fun A k ↦ by
    by_cases hk : k ∈ A <;> simp [mixRate, hk, hp k, hq k]
  have key : ∀ A : Finset (Fin n),
      ∑ S, |prob p S - prob (mixRate p q A) S| ≤ 2 * ∑ j ∈ A, |p j - q j| := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have e : mixRate p q ∅ = p := by funext k; simp [mixRate]
      simp [e]
    | insert j A hj ih =>
      have e : mixRate p q (insert j A) = update (mixRate p q A) j (q j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [mixRate]
        · simp [mixRate, hk]
      have hjA : mixRate p q A j = p j := by simp [mixRate, hj]
      have h1 := sum_abs_prob_update_le (hr A) j (q j)
      rw [hjA] at h1
      rw [e, sum_insert hj, mul_add]
      calc ∑ S, |prob p S - prob (update (mixRate p q A) j (q j)) S|
          ≤ ∑ S, (|prob p S - prob (mixRate p q A) S| +
              |prob (mixRate p q A) S - prob (update (mixRate p q A) j (q j)) S|) :=
            sum_le_sum fun S _ ↦ abs_sub_le _ _ _
        _ ≤ _ := by rw [sum_add_distrib]; linarith
  have hu : mixRate p q univ = q := by funext k; simp [mixRate]
  have := key univ
  rwa [hu] at this

/-- Changing the rates of one date, with the continuation fixed. -/
lemma abs_out_sub_out_le (r : Finset (Fin n) → E n) {p q : E n} (hp : IsRate p)
    (hq : IsRate q) (D : E n) {M : ℝ} {i : Fin n} (hr : ∀ S, |r S i| ≤ M) (hD : |D i| ≤ M) :
    |out r p D i - out r q D i| ≤ 2 * M * ∑ j, |p j - q j| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hD
  have hv : ∀ S : Finset (Fin n), |(if S = ∅ then D i else r S i)| ≤ M := fun S ↦ by
    split_ifs
    exacts [hD, hr S]
  rw [out_apply, out_apply, ← sum_sub_distrib]
  calc _ ≤ ∑ S, |prob p S - prob q S| * M := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ ↦ ?_)
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hv S) (abs_nonneg _)
    _ = (∑ S, |prob p S - prob q S|) * M := (sum_mul _ _ _).symm
    _ ≤ (2 * ∑ j, |p j - q j|) * M :=
        mul_le_mul_of_nonneg_right (sum_abs_prob_sub_le hp hq) hM
    _ = 2 * M * ∑ j, |p j - q j| := by ring

/-! ### Profiles -/

/-- The profile `σ` without its first date. -/
def drop1 (σ : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ := fun j t ↦ σ j (t + 1)

lemma cons_rates_drop1 (σ : Fin n → ℕ → ℝ) : cons (rates σ 0) (drop1 σ) = σ := by
  funext j t
  cases t <;> rfl

lemma valid_drop1 {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) : Valid (drop1 σ) :=
  fun j t ↦ hσ j (t + 1)

lemma payoff_eq_out (r : Finset (Fin n) → E n) {σ : Fin n → ℕ → ℝ} (hσ : Valid σ)
    (i : Fin n) : payoff r σ i = out r (rates σ 0) (payoff r (drop1 σ)) i := by
  have h := payoff_cons r (isRate_rates hσ 0) (valid_drop1 hσ) i
  rwa [cons_rates_drop1] at h

lemma survTo_succ_drop1 (σ : Fin n → ℕ → ℝ) (K : ℕ) :
    survTo σ (K + 1) = prob (rates σ 0) ∅ * survTo (drop1 σ) K := by
  have h := survTo_cons_succ (rates σ 0) (drop1 σ) K
  rwa [cons_rates_drop1] at h

/-- `abs_payoff_le` with an arbitrary bound `M`. -/
lemma abs_payoff_le_of (r : Finset (Fin n) → E n) {σ : Fin n → ℕ → ℝ} (hσ : Valid σ)
    {i : Fin n} {M : ℝ} (hb : ∀ S, |r S i| ≤ M) : |payoff r σ i| ≤ M := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have := payoff_mono (fun _ _ ↦ -M) hσ (r' := r) (i := i) fun S ↦ (abs_le.1 (hb S)).1
    rwa [payoff_const (fun _ _ ↦ -M) hσ (i := i) (k := -M) fun _ ↦ rfl] at this
  · have := payoff_mono r hσ (r' := fun _ _ ↦ M) (i := i) fun S ↦ (abs_le.1 (hb S)).2
    rwa [payoff_const (fun _ _ ↦ M) hσ (i := i) (k := M) fun _ ↦ rfl] at this

/-- Payoffs of two profiles differ by at most `2M` times the `ℓ¹` distance of
their first `K` dates, plus `2M` times the survival of `σ` to date `K`. -/
lemma abs_payoff_sub_le' (r : Finset (Fin n) → E n) {σ σ' : Fin n → ℕ → ℝ}
    (hσ : Valid σ) (hσ' : Valid σ') {M : ℝ} (hM : ∀ S i, |r S i| ≤ M) (K : ℕ) (i : Fin n) :
    |payoff r σ i - payoff r σ' i| ≤
      2 * M * ∑ t ∈ range K, ∑ j, |σ j t - σ' j t| + 2 * M * survTo σ K := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅ i)
  induction K generalizing σ σ' with
  | zero =>
    rw [range_zero, sum_empty, survTo_zero]
    have h1 := abs_le.1 (abs_payoff_le_of r hσ (i := i) fun S ↦ hM S i)
    have h2 := abs_le.1 (abs_payoff_le_of r hσ' (i := i) fun S ↦ hM S i)
    rw [abs_le]
    constructor <;> linarith
  | succ K ih =>
    have hp := isRate_rates hσ 0
    have hq := isRate_rates hσ' 0
    have ihK := ih (valid_drop1 hσ) (valid_drop1 hσ')
    have e1 : ∑ t ∈ range K, ∑ j, |drop1 σ j t - drop1 σ' j t| =
        ∑ t ∈ range K, ∑ j, |σ j (t + 1) - σ' j (t + 1)| := rfl
    have e2 : ∑ j, |rates σ 0 j - rates σ' 0 j| = ∑ j, |σ j 0 - σ' j 0| := rfl
    rw [e1] at ihK
    have hD := abs_payoff_le_of r (valid_drop1 hσ') (i := i) fun S ↦ hM S i
    have h1 := abs_out_sub_out_le r hp hq (payoff r (drop1 σ')) (fun S ↦ hM S i) hD
    rw [e2] at h1
    have h2 := out_sub r (rates σ 0) (payoff r (drop1 σ)) (payoff r (drop1 σ')) i
    unfold surv at h2
    have hs0 := prob_nonneg hp ∅
    have hs1 := prob_le_one hp ∅
    have hA : 0 ≤ 2 * M * ∑ t ∈ range K, ∑ j, |σ j (t + 1) - σ' j (t + 1)| :=
      mul_nonneg (mul_nonneg zero_le_two hM0)
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h3 := mul_le_of_le_one_left hA hs1
    have h4 := mul_le_mul_of_nonneg_left ihK hs0
    rw [payoff_eq_out r hσ, payoff_eq_out r hσ', survTo_succ_drop1, sum_range_succ']
    calc _ ≤ |out r (rates σ 0) (payoff r (drop1 σ)) i -
            out r (rates σ 0) (payoff r (drop1 σ')) i| +
          |out r (rates σ 0) (payoff r (drop1 σ')) i -
            out r (rates σ' 0) (payoff r (drop1 σ')) i| := abs_sub_le _ _ _
      _ = prob (rates σ 0) ∅ * |payoff r (drop1 σ) i - payoff r (drop1 σ') i| +
          |out r (rates σ 0) (payoff r (drop1 σ')) i -
            out r (rates σ' 0) (payoff r (drop1 σ')) i| := by
          rw [h2, abs_mul, abs_of_nonneg hs0]
      _ ≤ _ := by linarith

/-- If `σ` has stopped for sure by date `K`, only the first `K` dates count. -/
lemma abs_payoff_sub_le (r : Finset (Fin n) → E n) {σ σ' : Fin n → ℕ → ℝ}
    (hσ : Valid σ) (hσ' : Valid σ') {M : ℝ} (hM : ∀ S i, |r S i| ≤ M) (K : ℕ)
    (hK : survTo σ K = 0) (i : Fin n) :
    |payoff r σ i - payoff r σ' i| ≤ 2 * M * ∑ t ∈ range K, ∑ j, |σ j t - σ' j t| := by
  have h := abs_payoff_sub_le' r hσ hσ' hM K i
  rwa [hK, mul_zero, add_zero] at h

end Sublevel.Sem
