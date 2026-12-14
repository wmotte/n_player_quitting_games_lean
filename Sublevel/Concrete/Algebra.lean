import Sublevel.OneDate

/-!
# Algebra of the one-date game

Multilinearity of `out` in each quit rate, the survival probabilities
`π = prob p ∅` and `U_i = prob (update p i 0) ∅`, pure profiles, solo play,
and the elementary bounds that Section 2 of the paper uses.
-/

namespace Sublevel.Concrete

open Finset Function

variable {n : ℕ}

/-- The pure profile in which exactly the coalition `T` quits. -/
def ind (T : Finset (Fin n)) : E n := fun l ↦ if l ∈ T then 1 else 0

/-- Survival probability `π`. -/
def surv (p : E n) : ℝ := prob p ∅

/-- `U_i`, the probability that no opponent of `i` quits. -/
def Uc (p : E n) (i : Fin n) : ℝ := prob (update p i 0) ∅

lemma prod_split {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) (f : Fin n → ℝ) :
    ∏ k ∈ s, f k = f i * ∏ k ∈ s \ {i}, f k :=
  prod_eq_mul_prod_sdiff_singleton i f fun h ↦ absurd hi h

lemma prod_one_sub_update {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) (p : E n) (x : ℝ) :
    ∏ k ∈ s, (1 - update p i x k) = (1 - x) * ∏ k ∈ s \ {i}, (1 - p k) := by
  rw [prod_split hi]
  congr 1
  · simp
  · refine prod_congr rfl fun k hk ↦ ?_
    have : k ≠ i := by simpa using (mem_sdiff.1 hk).2
    rw [update_of_ne this]

lemma prod_one_sub_update_of_notMem {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (p : E n)
    (x : ℝ) : ∏ k ∈ s, (1 - update p i x k) = ∏ k ∈ s, (1 - p k) := by
  refine prod_congr rfl fun k hk ↦ ?_
  have : k ≠ i := by rintro rfl; exact hi hk
  rw [update_of_ne this]

/-- `prob` is affine in each rate. -/
lemma prob_lin (p : E n) (S : Finset (Fin n)) (i : Fin n) :
    prob p S = p i * prob (update p i 1) S + (1 - p i) * prob (update p i 0) S := by
  unfold prob
  by_cases hi : i ∈ S
  · have hc : i ∉ Sᶜ := by simpa using hi
    rw [prod_update_of_mem hi, prod_update_of_mem hi, prod_one_sub_update_of_notMem hc,
      prod_one_sub_update_of_notMem hc, prod_split hi p]
    ring
  · have hc : i ∈ Sᶜ := by simpa using hi
    rw [prod_update_of_notMem hi, prod_update_of_notMem hi, prod_one_sub_update hc,
      prod_one_sub_update hc, prod_split hc (fun k ↦ 1 - p k)]
    ring

lemma prob_pure (T S : Finset (Fin n)) : prob (ind T) S = if S = T then 1 else 0 := by
  unfold prob ind
  split_ifs with h
  · subst h
    rw [prod_eq_one fun l hl ↦ if_pos hl, prod_eq_one fun l hl ↦ ?_, one_mul]
    rw [if_neg (by simpa using hl), sub_zero]
  · by_cases hST : S ⊆ T
    · have hTS : ¬ T ⊆ S := fun h' ↦ h (Subset.antisymm hST h')
      obtain ⟨l, hlT, hlS⟩ := not_subset.1 hTS
      exact mul_eq_zero_of_right _ (prod_eq_zero (i := l) (by simpa using hlS) (by simp [hlT]))
    · obtain ⟨l, hlS, hlT⟩ := not_subset.1 hST
      exact mul_eq_zero_of_left (prod_eq_zero (i := l) hlS (by simp [hlT])) _

lemma sum_prob (p : E n) : ∑ S, prob p S = 1 := by
  have h := (Finset.prod_add p (fun i ↦ 1 - p i) univ).symm
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  simpa [prob, compl_eq_univ_sdiff] using h

lemma isRate_update {p : E n} (hp : IsRate p) (i : Fin n) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    IsRate (update p i x) := by
  intro l
  by_cases hl : l = i
  · subst hl; simp [h0, h1]
  · simp [update_of_ne hl, hp l]

lemma prob_nonneg {p : E n} (hp : IsRate p) (S : Finset (Fin n)) : 0 ≤ prob p S :=
  mul_nonneg (prod_nonneg fun i _ ↦ (hp i).1) (prod_nonneg fun i _ ↦ sub_nonneg.2 (hp i).2)

lemma prob_le_one {p : E n} (hp : IsRate p) (S : Finset (Fin n)) : prob p S ≤ 1 := by
  rw [← sum_prob p]
  exact single_le_sum (fun T _ ↦ prob_nonneg hp T) (mem_univ S)

lemma prob_update_one_empty (p : E n) (i : Fin n) : prob (update p i 1) ∅ = 0 := by
  unfold prob
  exact mul_eq_zero_of_right _ (prod_eq_zero (i := i) (by simp) (by simp))

lemma prob_update_zero_of_mem (p : E n) {i : Fin n} {S : Finset (Fin n)} (hi : i ∈ S) :
    prob (update p i 0) S = 0 := by
  unfold prob
  exact mul_eq_zero_of_left (prod_eq_zero hi (by simp)) _

lemma prob_update_one_single (p : E n) (i : Fin n) : prob (update p i 1) {i} = Uc p i := by
  unfold Uc prob
  rw [prod_singleton, update_self, one_mul, prod_empty, one_mul, compl_empty,
    prod_one_sub_update (mem_univ i), sub_zero, one_mul,
    prod_one_sub_update_of_notMem (by simp), compl_eq_univ_sdiff]

lemma surv_eq (p : E n) (i : Fin n) : surv p = (1 - p i) * Uc p i := by
  unfold surv Uc
  rw [prob_lin p ∅ i, prob_update_one_empty]
  ring

lemma prob_single (p : E n) (i : Fin n) : prob p {i} = p i * Uc p i := by
  rw [prob_lin p {i} i, prob_update_zero_of_mem p (mem_singleton_self i),
    prob_update_one_single]
  ring

lemma Uc_nonneg {p : E n} (hp : IsRate p) (i : Fin n) : 0 ≤ Uc p i :=
  prob_nonneg (isRate_update hp i le_rfl zero_le_one) ∅

lemma Uc_le_one {p : E n} (hp : IsRate p) (i : Fin n) : Uc p i ≤ 1 :=
  prob_le_one (isRate_update hp i le_rfl zero_le_one) ∅

lemma surv_nonneg {p : E n} (hp : IsRate p) : 0 ≤ surv p := prob_nonneg hp ∅

lemma surv_le_one {p : E n} (hp : IsRate p) : surv p ≤ 1 := prob_le_one hp ∅

/-! ### `out` -/

variable (r : Finset (Fin n) → E n)

lemma out_apply (p D : E n) (i : Fin n) :
    out r p D i = ∑ S, prob p S * (if S = ∅ then D i else r S i) := by
  simp only [out, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun S _ ↦ ?_
  split_ifs <;> rfl

lemma out_lin (p D : E n) (i : Fin n) :
    out r p D = p i • out r (update p i 1) D + (1 - p i) • out r (update p i 0) D := by
  unfold out
  rw [smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [prob_lin p S i, add_smul, mul_smul, mul_smul]

lemma out_D (p D : E n) : out r p D = out r p 0 + prob p ∅ • D := by
  unfold out
  rw [← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ _ (mem_univ ∅), if_pos rfl,
    if_pos rfl, smul_zero, zero_add]
  have : ∑ S ∈ univ.erase ∅, prob p S • (if S = ∅ then D else r S) =
      ∑ S ∈ univ.erase ∅, prob p S • (if S = ∅ then (0 : E n) else r S) :=
    sum_congr rfl fun S hS ↦ by rw [if_neg (ne_of_mem_erase hS), if_neg (ne_of_mem_erase hS)]
  rw [this, add_comm]

lemma out_coord (p D : E n) (i : Fin n) :
    out r p D i = p i * quitPay r p i + (1 - p i) * waitPay r p D i := by
  have h := congrFun (out_lin r p D i) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [h, out_D r (update p i 1) D, prob_update_one_empty, zero_smul, add_zero]
  rfl

lemma waitPay_sub (p D D' : E n) (i : Fin n) :
    waitPay r p D i - waitPay r p D' i = Uc p i * (D i - D' i) := by
  unfold waitPay Uc
  rw [out_D r _ D, out_D r _ D']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma out_sub (p D D' : E n) (i : Fin n) :
    out r p D i - out r p D' i = surv p * (D i - D' i) := by
  rw [out_D r p D, out_D r p D']
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, surv]
  ring

lemma prepend_fst_sub (p D : E n) (x : E n × E n) (i : Fin n) :
    (prepend r p x).1 i - out r p D i = surv p * (x.1 i - D i) := by
  rw [out_coord, surv_eq p i]
  simp only [prepend]
  have := waitPay_sub r p x.1 D i
  linear_combination (1 - p i) * this

lemma out_pure (T : Finset (Fin n)) (D : E n) :
    out r (ind T) D = if T = ∅ then D else r T := by
  unfold out
  simp_rw [prob_pure, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq' univ T, if_pos (mem_univ T)]

lemma ind_empty : (ind ∅ : E n) = 0 := by
  funext l; simp [ind]

lemma update_zero_one (i : Fin n) : update (0 : E n) i 1 = ind {i} := by
  funext l
  by_cases hl : l = i
  · subst hl; simp [ind]
  · simp [ind, update_of_ne hl, hl]

lemma out_zero (D : E n) : out r 0 D = D := by
  rw [← ind_empty, out_pure, if_pos rfl]

lemma quitPay_zero (i : Fin n) : quitPay r 0 i = r {i} i := by
  unfold quitPay
  rw [update_zero_one, out_pure, if_neg (singleton_ne_empty i)]

lemma waitPay_zero (D : E n) (i : Fin n) : waitPay r 0 D i = D i := by
  unfold waitPay
  rw [show update (0 : E n) i 0 = 0 from update_eq_self_iff.2 rfl, out_zero]

lemma out_bound {p : E n} (hp : IsRate p) {D : E n} (hD : ∀ i, |D i| ≤ 1)
    (hr : ∀ S i, |r S i| ≤ 1) (i : Fin n) : |out r p D i| ≤ 1 := by
  rw [out_apply]
  calc |∑ S, prob p S * (if S = ∅ then D i else r S i)|
      ≤ ∑ S, |prob p S * (if S = ∅ then D i else r S i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S, prob p S := by
        refine sum_le_sum fun S _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (prob_nonneg hp S)]
        refine mul_le_of_le_one_right (prob_nonneg hp S) ?_
        split_ifs
        · exact hD i
        · exact hr S i
    _ = 1 := sum_prob p

/-- Quitting pays at most the mass `1 - U_i` outside the solo coalition. -/
lemma quitPay_le {p : E n} (hp : IsRate p) (hr : ∀ S i, |r S i| ≤ 1)
    (hsolo : ∀ i, r {i} i = 0) (i : Fin n) : quitPay r p i ≤ 1 - Uc p i := by
  have hq := isRate_update hp i zero_le_one le_rfl
  have key : ∑ S, prob (update p i 1) S * (1 - if S = {i} then 1 else 0) = 1 - Uc p i := by
    simp [mul_sub, sum_sub_distrib, sum_prob, prob_update_one_single]
  unfold quitPay
  rw [out_apply, ← key]
  refine sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ (prob_nonneg hq S)
  by_cases h0 : S = ∅
  · subst h0
    simp
  · rw [if_neg h0]
    by_cases h1 : S = {i}
    · subst h1; simp [hsolo]
    · rw [if_neg h1, sub_zero]
      exact (abs_le.1 (hr S i)).2

/-- Waiting pays at least `U_i D_i - (1 - U_i)`. -/
lemma waitPay_ge {p : E n} (hp : IsRate p) (hr : ∀ S i, |r S i| ≤ 1) (D : E n)
    (i : Fin n) : Uc p i * D i - (1 - Uc p i) ≤ waitPay r p D i := by
  have hq := isRate_update hp i le_rfl zero_le_one
  unfold waitPay
  rw [out_apply]
  have : ∑ S, prob (update p i 0) S * (-1 + if S = ∅ then D i + 1 else 0) =
      Uc p i * D i - (1 - Uc p i) := by
    simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← sum_mul, sum_prob]
    unfold Uc
    ring
  rw [← this]
  refine sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left ?_ (prob_nonneg hq S)
  split_ifs
  · linarith
  · linarith [(abs_le.1 (hr S i)).1]

lemma continuous_prob (S : Finset (Fin n)) : Continuous fun p : E n ↦ prob p S :=
  (continuous_finsetProd _ fun i _ ↦ continuous_apply i).mul
    (continuous_finsetProd _ fun i _ ↦ continuous_const.sub (continuous_apply i))

lemma continuous_out : Continuous fun x : E n × E n ↦ out r x.1 x.2 := by
  unfold out
  refine continuous_finset_sum _ fun S _ ↦ ?_
  refine ((continuous_prob S).comp continuous_fst).smul ?_
  · split_ifs
    · exact continuous_snd
    · exact continuous_const

/-! ### Solo play -/

lemma solo_update_one (j : Fin n) (s : ℝ) : update (update (0 : E n) j s) j 1 = ind {j} := by
  rw [update_idem, update_zero_one]

lemma solo_update_zero (j : Fin n) (s : ℝ) : update (update (0 : E n) j s) j 0 = 0 := by
  rw [update_idem]; exact update_eq_self_iff.2 rfl

lemma solo_isRate (j : Fin n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    IsRate (update (0 : E n) j s) :=
  isRate_update (show IsRate (0 : E n) from fun _ ↦ ⟨le_rfl, zero_le_one⟩) j h0 h1

lemma out_solo (j : Fin n) (s : ℝ) (D : E n) :
    out r (update (0 : E n) j s) D = s • r {j} + (1 - s) • D := by
  rw [out_lin r _ D j, solo_update_one, solo_update_zero, out_pure, if_neg (singleton_ne_empty j),
    out_zero, update_self]

lemma prob_zero_empty : prob (0 : E n) ∅ = 1 := by
  rw [← ind_empty, prob_pure, if_pos rfl]

lemma Uc_solo_self (j : Fin n) (s : ℝ) : Uc (update (0 : E n) j s) j = 1 := by
  unfold Uc; rw [solo_update_zero, prob_zero_empty]

lemma surv_solo (j : Fin n) (s : ℝ) : surv (update (0 : E n) j s) = 1 - s := by
  rw [surv_eq _ j, Uc_solo_self, update_self, mul_one]

lemma Uc_solo_other {j i : Fin n} (h : i ≠ j) (s : ℝ) : Uc (update (0 : E n) j s) i = 1 - s := by
  unfold Uc
  rw [show update (update (0 : E n) j s) i 0 = update (0 : E n) j s from
    update_eq_self_iff.2 (by simp [update_of_ne h])]
  exact surv_solo j s

lemma quitPay_solo_self (hsolo : ∀ i, r {i} i = 0) (j : Fin n) (s : ℝ) :
    quitPay r (update (0 : E n) j s) j = 0 := by
  unfold quitPay
  rw [solo_update_one, out_pure, if_neg (singleton_ne_empty j), hsolo]

lemma waitPay_solo_self (j : Fin n) (s : ℝ) (Z : E n) :
    waitPay r (update (0 : E n) j s) Z j = Z j := by
  unfold waitPay
  rw [solo_update_zero, out_zero]

/-- Against solo play by `i` at rate `u`, player `k ≠ i` earns `u J_{ki}` on quitting. -/
lemma quitPay_solo_other (hsolo : ∀ i, r {i} i = 0) {i k : Fin n} (hki : k ≠ i) (u : ℝ) :
    quitPay r (update (0 : E n) i u) k = u * r {k, i} k := by
  unfold quitPay
  have h1 : update (update (update (0 : E n) i u) k 1) i 1 = ind {k, i} := by
    funext l
    by_cases hli : l = i
    · subst hli; simp [ind]
    · by_cases hlk : l = k
      · subst hlk; simp [ind, hli]
      · simp [ind, update_of_ne hli, update_of_ne hlk, hli, hlk]
  have h0 : update (update (update (0 : E n) i u) k 1) i 0 = ind {k} := by
    funext l
    by_cases hli : l = i
    · subst hli; simp [ind, hki.symm]
    · by_cases hlk : l = k
      · subst hlk; simp [ind, hli]
      · simp [ind, update_of_ne hli, update_of_ne hlk, hlk]
  have := congrFun (out_lin r (update (update (0 : E n) i u) k 1) 0 i) k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, h1, h0, out_pure, out_pure, if_neg (by simp), if_neg (singleton_ne_empty k), hsolo,
    update_of_ne hki.symm, update_self]
  ring

lemma waitPay_solo_other {i k : Fin n} (hki : k ≠ i) (u : ℝ) (D : E n) :
    waitPay r (update (0 : E n) i u) D k = u * r {i} k + (1 - u) * D k := by
  unfold waitPay
  rw [show update (update (0 : E n) i u) k 0 = update (0 : E n) i u from
    update_eq_self_iff.2 (by simp [update_of_ne hki]), out_solo]
  simp

end Sublevel.Concrete
