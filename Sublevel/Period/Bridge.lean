import Sublevel.Period.Dates

/-!
# From quit probabilities to planned dates

Section 1.1 of `paper/n_player_periodic_equilibria.tex`. If nobody survives
to date `N`, the payoff of a profile equals the expected payoff of the first
quitters under independent planned dates with the laws `lawsOf N σ`. The
payoff is linear in one player's law, so a deviation is an average of
deviations to fixed dates. Conversely every law on `0, …, c - 1` comes from a
sequence of conditional quit probabilities.
-/

namespace Sublevel.Dates

open Finset Sem

variable {n N c : ℕ}

/-! ### Laws of sequences -/

/-- Survival of one player's own plan up to date `t`. -/
def survOwn (s : ℕ → ℝ) (t : ℕ) : ℝ := ∏ u ∈ range t, (1 - s u)

/-- `lawOf` as a function on `ℕ`. -/
def lawNat (N : ℕ) (s : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x < N then s x * survOwn s x else survOwn s N

lemma lawOf_eq (s : ℕ → ℝ) (x : Fin (N + 1)) : lawOf N s x = lawNat N s x := rfl

lemma survOwn_succ (s : ℕ → ℝ) (t : ℕ) : survOwn s (t + 1) = survOwn s t * (1 - s t) := by
  simp [survOwn, prod_range_succ]

lemma survOwn_nonneg {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (t : ℕ) : 0 ≤ survOwn s t :=
  prod_nonneg fun u _ ↦ by linarith [(hs u).2]

lemma lawNat_nonneg {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (x : ℕ) : 0 ≤ lawNat N s x := by
  unfold lawNat
  split_ifs
  · exact mul_nonneg (hs x).1 (survOwn_nonneg hs x)
  · exact survOwn_nonneg hs N

/-- Mass of the dates `t, …, N` (with `N` meaning never). -/
lemma sum_Ico_lawNat (s : ℕ → ℝ) {t : ℕ} (ht : t ≤ N) :
    ∑ x ∈ Ico t (N + 1), lawNat N s x = survOwn s t := by
  induction ht using Nat.decreasingInduction with
  | self => simp [lawNat]
  | of_succ t htN ih =>
    rw [sum_eq_sum_Ico_succ_bot (by omega), ih, lawNat, if_pos htN, survOwn_succ]
    ring

lemma sum_fin_eq_range (f : ℕ → ℝ) : ∑ x : Fin (N + 1), f x = ∑ x ∈ range (N + 1), f x :=
  Fin.sum_univ_eq_sum_range f (N + 1)

lemma isLaws_lawsOf {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) : IsLaws (lawsOf N σ) := fun j ↦ by
  have hs : ∀ t, 0 ≤ σ j t ∧ σ j t ≤ 1 := hσ j
  refine ⟨fun x ↦ lawNat_nonneg hs x, ?_⟩
  simp only [lawsOf, lawOf_eq]
  rw [sum_fin_eq_range (lawNat N (σ j)), range_eq_Ico, sum_Ico_lawNat _ (Nat.zero_le N)]
  simp [survOwn]

/-! ### The first quitters, date by date -/

/-- Indicator that player `j` with date `x` fits the event "the first quitters
are `S` at date `t`". -/
def fits (t : ℕ) (S : Finset (Fin n)) (j : Fin n) (x : Fin (N + 1)) : ℝ :=
  if j ∈ S then (if (x : ℕ) = t then 1 else 0) else (if t < (x : ℕ) then 1 else 0)

/-- Indicator that a date is never. -/
def isNever (x : Fin (N + 1)) : ℝ := if x = Fin.last N then 1 else 0

lemma prod_fits (t : ℕ) (S : Finset (Fin n)) (d : Fin n → Fin (N + 1)) :
    ∏ j, fits t S j (d j) =
      if (∀ j ∈ S, (d j : ℕ) = t) ∧ ∀ j ∉ S, t < (d j : ℕ) then 1 else 0 := by
  have : ∀ j, fits t S j (d j) =
      if (j ∈ S → (d j : ℕ) = t) ∧ (j ∉ S → t < (d j : ℕ)) then 1 else 0 := by
    intro j; unfold fits; by_cases hj : j ∈ S <;> simp [hj]
  simp_rw [this, prod_boole]
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨fun j hj ↦ (h j (mem_univ _)).1 hj, fun j hj ↦ (h j (mem_univ _)).2 hj⟩
  · intro h j _; exact ⟨h.1 j, h.2 j⟩

lemma prod_isNever (d : Fin n → Fin (N + 1)) :
    ∏ j, isNever (d j) = if ∀ j, d j = Fin.last N then 1 else 0 := by
  simp [isNever, prod_boole]

lemma first_empty_iff_never (d : Fin n → Fin (N + 1)) :
    first d = ∅ ↔ ∀ j, d j = Fin.last N := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨j0, hj0⟩ := hne
    obtain ⟨j, -, hj⟩ := exists_min_image univ d ⟨j0, mem_univ _⟩
    have hjn : d j ≠ Fin.last N := fun h' ↦ hj0 (le_antisymm (Fin.le_last _)
      (h' ▸ hj j0 (mem_univ _)))
    have : j ∈ first d := by simp [first, hjn, fun k ↦ hj k (mem_univ k)]
    rw [h] at this; simp at this
  · intro h
    ext j; simp [first, h]

/-- The pointwise identity behind `dpay_apply_sum`: the payoff of the first
quitters, split by their date `t < N` and set `S`. -/
lemma r_first_eq (r : Finset (Fin n) → E n) (i : Fin n) (d : Fin n → Fin (N + 1)) :
    r (first d) i = ∑ t ∈ range N, ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
      (∏ j, fits t S j (d j)) * r S i + (∏ j, isNever (d j)) * r ∅ i := by
  simp_rw [prod_fits, prod_isNever]
  by_cases h0 : first d = ∅
  · have hall := (first_empty_iff_never d).1 h0
    rw [h0, if_pos hall]
    have : ∀ t ∈ range N, ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
        (if (∀ j ∈ S, (d j : ℕ) = t) ∧ ∀ j ∉ S, t < (d j : ℕ) then (1 : ℝ) else 0) * r S i = 0 := by
      intro t ht S hS
      rw [if_neg, zero_mul]
      rintro ⟨h1, -⟩
      obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hS).2
      have := h1 j hj
      rw [hall j, Fin.val_last] at this
      exact absurd (mem_range.1 ht) (by omega)
    rw [sum_eq_zero fun t ht ↦ sum_eq_zero (this t ht)]
    ring
  · obtain ⟨j0, hj0⟩ := nonempty_iff_ne_empty.2 h0
    have hj0' := (mem_filter.1 hj0).2
    set t0 : ℕ := (d j0 : ℕ) with ht0
    have ht0N : t0 < N := by
      have := Fin.val_lt_last hj0'.1
      simpa using this
    have hnotall : ¬ ∀ j, d j = Fin.last N := fun h ↦ hj0'.1 (h j0)
    rw [if_neg hnotall, zero_mul, add_zero]
    -- characterize the event
    have hev : ∀ t S, ((∀ j ∈ S, (d j : ℕ) = t) ∧ ∀ j ∉ S, t < (d j : ℕ)) → S ≠ ∅ →
        S = first d ∧ t = t0 := by
      intro t S ⟨h1, h2⟩ hS
      obtain ⟨j1, hj1⟩ := nonempty_iff_ne_empty.2 hS
      have hmin : ∀ k, (d j1 : ℕ) ≤ d k := by
        intro k; by_cases hk : k ∈ S
        · rw [h1 j1 hj1, h1 k hk]
        · rw [h1 j1 hj1]; exact (h2 k hk).le
      have htt0 : t = t0 := by
        have a := hmin j0
        have b := hj0'.2 j1
        rw [h1 j1 hj1] at a
        have b' : (d j0 : ℕ) ≤ d j1 := b
        rw [h1 j1 hj1] at b'
        omega
      subst htt0
      refine ⟨?_, rfl⟩
      ext j
      simp only [first, mem_filter, mem_univ, true_and]
      constructor
      · intro hj
        refine ⟨?_, fun k ↦ ?_⟩
        · intro hl
          have := h1 j hj
          rw [hl, Fin.val_last] at this
          omega
        · show (d j : ℕ) ≤ d k
          rw [h1 j hj]; exact (h1 j1 hj1) ▸ hmin k
      · rintro ⟨-, hjm⟩
        by_contra hjS
        have := h2 j hjS
        have h' : (d j : ℕ) ≤ d j0 := hjm j0
        omega
    rw [sum_eq_single t0, sum_eq_single (first d)]
    · rw [if_pos, one_mul]
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have a : (d j : ℕ) ≤ d j0 := (mem_filter.1 hj).2.2 j0
        have b : (d j0 : ℕ) ≤ d j := hj0'.2 j
        omega
      · have b : (d j0 : ℕ) ≤ d j := hj0'.2 j
        rcases b.lt_or_eq with b | b
        · exact b
        · exfalso; apply hj
          simp only [first, mem_filter, mem_univ, true_and]
          refine ⟨fun hl ↦ hj0'.1 ?_, fun k ↦ ?_⟩
          · exact Fin.ext (by rw [b, hl])
          · show (d j : ℕ) ≤ d k
            rw [← b]; exact hj0'.2 k
    · intro S hS hne
      rw [if_neg, zero_mul]
      intro h
      exact hne (hev t0 S h (mem_filter.1 hS).2).1
    · intro h; exfalso; exact h (by simp [h0])
    · intro t _ hne
      refine sum_eq_zero fun S hS ↦ ?_
      rw [if_neg, zero_mul]
      intro h
      exact hne (hev t S h (mem_filter.1 hS).2).2
    · intro h; exact absurd (mem_range.2 ht0N) h

/-- Expanding a product of row sums. -/
lemma sum_prod_mul (L : Laws n N) (f : Fin n → Fin (N + 1) → ℝ) :
    ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) * ∏ j, f j (d j) =
      ∏ j, ∑ x, L j x * f j x := by
  rw [prod_univ_sum]
  simp [prod_mul_distrib, Fintype.piFinset_univ]

/-- `dpay` split by the date and the set of the first quitters. -/
lemma dpay_apply_sum (r : Finset (Fin n) → E n) (L : Laws n N) (i : Fin n) :
    dpay r L i = ∑ t ∈ range N, ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
      (∏ j, ∑ x, L j x * fits t S j x) * r S i + (∏ j, ∑ x, L j x * isNever x) * r ∅ i := by
  simp only [dpay, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [r_first_eq r i, mul_add, mul_sum, sum_add_distrib]
  rw [sum_comm]
  congr 1
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [← sum_prod_mul, sum_mul]
    exact sum_congr rfl fun d _ ↦ by ring
  · rw [← sum_prod_mul, sum_mul]
    exact sum_congr rfl fun d _ ↦ by ring

/-! ### The payoff of a profile that stops by date `N` -/

lemma sum_lawOf_fits (s : ℕ → ℝ) {t : ℕ} (ht : t < N) (inS : Prop) [Decidable inS] :
    ∑ x : Fin (N + 1), lawOf N s x *
        (if inS then (if (x : ℕ) = t then 1 else 0) else (if t < (x : ℕ) then 1 else 0)) =
      if inS then s t * survOwn s t else survOwn s (t + 1) := by
  simp only [lawOf_eq]
  rw [sum_fin_eq_range (fun x ↦ lawNat N s x *
    (if inS then (if x = t then 1 else 0) else (if t < x then 1 else 0)))]
  split_ifs with h
  · simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' (range (N + 1)) t, if_pos (mem_range.2 (by omega)), lawNat, if_pos ht]
  · simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_Ico_lawNat s (show t + 1 ≤ N by omega)]
    congr 1
    ext x; simp only [mem_filter, mem_range, mem_Ico]; omega

lemma sum_lawOf_isNever (s : ℕ → ℝ) :
    ∑ x : Fin (N + 1), lawOf N s x * isNever x = survOwn s N := by
  simp only [isNever, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  simp [lawOf, survOwn]

lemma survTo_eq_prod (σ : Fin n → ℕ → ℝ) (t : ℕ) : survTo σ t = ∏ j, survOwn (σ j) t := by
  rw [survTo, prod_comm]; rfl

lemma survTo_eq_zero_of {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) {N : ℕ} (hN : survTo σ N = 0)
    {t : ℕ} (ht : N ≤ t) : survTo σ t = 0 :=
  le_antisymm (hN ▸ survTo_anti hσ ht) (survTo_nonneg hσ t)

lemma survInf_eq_zero_of {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) {N : ℕ} (hN : survTo σ N = 0) :
    survInf σ = 0 :=
  le_antisymm (hN ▸ ciInf_le (survTo_bdd hσ) N) (survInf_nonneg hσ)

/-- Section 1.1: if nobody survives to date `N`, the payoff is the expected
payoff of the first quitters under independent planned dates. -/
theorem payoff_eq_dpay (r : Finset (Fin n) → E n) {σ : Fin n → ℕ → ℝ} (hσ : Valid σ)
    {N : ℕ} (hN : survTo σ N = 0) (i : Fin n) :
    payoff r σ i = dpay r (lawsOf N σ) i := by
  rw [payoff_apply r hσ, survInf_eq_zero_of hσ hN, zero_mul, add_zero,
    tsum_eq_sum (s := range N) fun t ht ↦ by
      rw [survTo_eq_zero_of hσ hN (by simpa using ht), zero_mul],
    dpay_apply_sum]
  have hlast : ∏ j, ∑ x, lawsOf N σ j x * isNever x = 0 := by
    simp only [lawsOf, sum_lawOf_isNever, ← survTo_eq_prod, hN]
  rw [hlast, zero_mul, add_zero]
  refine sum_congr rfl fun t ht ↦ ?_
  have htN := mem_range.1 ht
  rw [stop, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have : ∀ j, ∑ x, lawsOf N σ j x * fits t S j x =
      if j ∈ S then σ j t * survOwn (σ j) t else survOwn (σ j) (t + 1) :=
    fun j ↦ sum_lawOf_fits (σ j) htN (j ∈ S)
  simp_rw [this]
  rw [← prod_mul_prod_compl S, prod_congr rfl fun j hj ↦ if_pos hj,
    prod_congr rfl fun j hj ↦ if_neg (mem_compl.1 hj), survTo_eq_prod,
    ← prod_mul_prod_compl S (fun j ↦ survOwn (σ j) t), prob]
  simp only [survOwn_succ, prod_mul_distrib, rates]
  ring

/-! ### Linearity in one player's law -/

lemma prod_update (L : Laws n N) (i : Fin n) (μ : Fin (N + 1) → ℝ) (d : Fin n → Fin (N + 1)) :
    ∏ j, Function.update L i μ j (d j) = μ (d i) * ∏ j ∈ univ.erase i, L j (d j) := by
  rw [← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The payoff is linear in the law of one player. -/
lemma dpay_update (r : Finset (Fin n) → E n) (L : Laws n N) (i : Fin n)
    (μ : Fin (N + 1) → ℝ) :
    dpay r (Function.update L i μ) = ∑ x, μ x • dpay r (Function.update L i (point x)) := by
  simp only [dpay, smul_sum, smul_smul, prod_update]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← sum_smul]
  congr 1
  simp [point, mul_ite, ite_mul]

/-- A deviation to a random date gains no more than the best fixed date. -/
lemma dpay_update_le (r : Finset (Fin n) → E n) (L : Laws n N) (i : Fin n)
    {μ : Fin (N + 1) → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) {V : ℝ}
    (hV : ∀ x, dpay r (Function.update L i (point x)) i ≤ V) :
    dpay r (Function.update L i μ) i ≤ V := by
  rw [dpay_update, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ x, μ x * dpay r (Function.update L i (point x)) i ≤ ∑ x, μ x * V :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hV x) (hμ0 x)
    _ = V := by rw [← sum_mul, hμ1, one_mul]

lemma lawsOf_update (σ : Fin n → ℕ → ℝ) (i : Fin n) (τ : ℕ → ℝ) :
    lawsOf N (Function.update σ i τ) = Function.update (lawsOf N σ) i (lawOf N τ) := by
  funext j x
  by_cases h : j = i
  · subst h; simp [lawsOf]
  · simp [lawsOf, Function.update_of_ne h]

/-! ### Fixed dates -/

/-- Quit exactly at date `x` (never if `x` is `Fin.last N`). -/
def dateSeq (N : ℕ) (x : Fin (N + 1)) : ℕ → ℝ :=
  fun t ↦ if (x : ℕ) < N ∧ t = x then 1 else 0

lemma dateSeq_mem (x : Fin (N + 1)) (t : ℕ) : 0 ≤ dateSeq N x t ∧ dateSeq N x t ≤ 1 := by
  unfold dateSeq; split_ifs <;> norm_num

lemma survOwn_dateSeq (x : Fin (N + 1)) (t : ℕ) :
    survOwn (dateSeq N x) t = if (x : ℕ) < N ∧ (x : ℕ) < t then 0 else 1 := by
  induction t with
  | zero => simp [survOwn]
  | succ t ih =>
    rw [survOwn_succ, ih]
    unfold dateSeq
    by_cases hx : (x : ℕ) < N
    · rcases lt_trichotomy (x : ℕ) t with h | h | h
      · simp [hx, h, show (x : ℕ) < t + 1 by omega]
      · subst h; simp [hx]
      · simp [hx, show ¬ (x : ℕ) < t + 1 by omega, show ¬ (x : ℕ) < t by omega,
          show t ≠ (x : ℕ) by omega]
    · simp [hx]

lemma lawOf_dateSeq (x : Fin (N + 1)) : lawOf N (dateSeq N x) = point x := by
  funext y
  simp only [lawOf_eq, lawNat, point, survOwn_dateSeq]
  by_cases hy : (y : ℕ) < N
  · rw [if_pos hy]
    unfold dateSeq
    by_cases hxy : y = x
    · subst hxy; simp [hy]
    · have hv : (y : ℕ) ≠ x := fun h ↦ hxy (Fin.ext h)
      rw [if_neg hxy]
      by_cases hx : (x : ℕ) < N
      · rcases lt_or_gt_of_ne hv with h | h
        · simp [hv, h.not_gt]
        · simp [hv, hx, h]
      · simp [hx]
  · rw [if_neg hy]
    have hyl : y = Fin.last N := Fin.ext (by have := y.isLt; simp; omega)
    subst hyl
    by_cases hx : (x : ℕ) < N
    · have : x ≠ Fin.last N := fun h ↦ by rw [h] at hx; simp at hx
      simp [hx, Ne.symm this]
    · have : x = Fin.last N := Fin.ext (by have := x.isLt; simp; omega)
      simp [this]

/-! ### Sequences from laws -/

/-- Mass of the dates `t, …, c` of a law, as a function on `ℕ`. -/
def tailMass (ℓ : Fin (c + 1) → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Fin (c + 1) ↦ t ≤ (x : ℕ)), ℓ x

/-- Conditional quit probabilities of a law, `1` once the law is exhausted. -/
noncomputable def condSeq (ℓ : Fin (c + 1) → ℝ) (t : ℕ) : ℝ :=
  if h : t < c then (if tailMass ℓ t = 0 then 1 else ℓ ⟨t, by omega⟩ / tailMass ℓ t) else 1

lemma tailMass_succ (ℓ : Fin (c + 1) → ℝ) {t : ℕ} (ht : t < c) :
    tailMass ℓ t = ℓ ⟨t, by omega⟩ + tailMass ℓ (t + 1) := by
  unfold tailMass
  rw [← add_sum_erase _ _ (show (⟨t, by omega⟩ : Fin (c + 1)) ∈
    univ.filter (fun x : Fin (c + 1) ↦ t ≤ (x : ℕ)) by simp)]
  congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [mem_erase, mem_filter, mem_univ, true_and, ne_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have : (x : ℕ) ≠ t := fun h ↦ h1 (Fin.ext h)
    omega
  · intro h
    exact ⟨fun h' ↦ by rw [h'] at h; simp at h, by omega⟩

lemma tailMass_nonneg {ℓ : Fin (c + 1) → ℝ} (h0 : ∀ x, 0 ≤ ℓ x) (t : ℕ) : 0 ≤ tailMass ℓ t :=
  sum_nonneg fun x _ ↦ h0 x

lemma condSeq_mem {ℓ : Fin (c + 1) → ℝ} (h0 : ∀ x, 0 ≤ ℓ x) (t : ℕ) :
    0 ≤ condSeq ℓ t ∧ condSeq ℓ t ≤ 1 := by
  unfold condSeq
  split_ifs with h1 h2
  · norm_num
  · have ht := tailMass_succ ℓ h1
    have hpos : 0 < tailMass ℓ t := lt_of_le_of_ne (tailMass_nonneg h0 t) (Ne.symm h2)
    have := tailMass_nonneg h0 (t + 1)
    refine ⟨div_nonneg (h0 _) hpos.le, (div_le_one hpos).2 ?_⟩
    linarith
  · norm_num

lemma survOwn_condSeq {ℓ : Fin (c + 1) → ℝ} (h0 : ∀ x, 0 ≤ ℓ x) (h1 : ∑ x, ℓ x = 1)
    {t : ℕ} (ht : t ≤ c) : survOwn (condSeq ℓ) t = tailMass ℓ t := by
  induction t with
  | zero => simp [survOwn, tailMass, h1]
  | succ t ih =>
    have htc : t < c := by omega
    rw [survOwn_succ, ih (by omega), condSeq, dif_pos htc, tailMass_succ ℓ htc]
    split_ifs with hz
    · have a := h0 ⟨t, by omega⟩
      have b := tailMass_nonneg h0 (t + 1)
      have : tailMass ℓ (t + 1) = 0 := by linarith
      rw [this]; ring
    · field_simp
      ring

/-- Every law with no mass on never comes from its conditional quit
probabilities. -/
lemma lawOf_condSeq {ℓ : Fin (c + 1) → ℝ} (h0 : ∀ x, 0 ≤ ℓ x) (h1 : ∑ x, ℓ x = 1)
    (hlast : ℓ (Fin.last c) = 0) : lawOf c (condSeq ℓ) = ℓ := by
  funext x
  simp only [lawOf_eq, lawNat]
  split_ifs with hx
  · rw [survOwn_condSeq h0 h1 hx.le, condSeq, dif_pos hx]
    split_ifs with hz
    · have := tailMass_succ ℓ hx
      have b := tailMass_nonneg h0 ((x : ℕ) + 1)
      have a := h0 x
      have : ℓ ⟨x, by omega⟩ = 0 := by linarith
      rw [hz, mul_zero, ← this]
    · rw [div_mul_cancel₀ _ hz]
  · rw [survOwn_condSeq h0 h1 le_rfl]
    have hxl : x = Fin.last c := Fin.ext (by have := x.isLt; simp; omega)
    subst hxl
    rw [hlast]
    unfold tailMass
    rw [sum_eq_single (Fin.last c)]
    · exact hlast
    · intro y hy hne
      exfalso; apply hne
      exact Fin.ext (by have := y.isLt; have := (mem_filter.1 hy).2; simp at *; omega)
    · simp

lemma condSeq_last {ℓ : Fin (c + 1) → ℝ} (hlast : ℓ (Fin.last c) = 0)
    (hc : 0 < c) : condSeq ℓ (c - 1) = 1 := by
  rw [condSeq, dif_pos (by omega)]
  split_ifs with hz
  · rfl
  · have := tailMass_succ ℓ (show c - 1 < c by omega)
    have hlt : tailMass ℓ (c - 1 + 1) = 0 := by
      rw [show c - 1 + 1 = c by omega]
      unfold tailMass
      rw [sum_eq_single (Fin.last c)]
      · exact hlast
      · intro y hy hne
        exfalso; apply hne
        exact Fin.ext (by have := y.isLt; have := (mem_filter.1 hy).2; simp at *; omega)
      · simp
    rw [hlt, add_zero] at this
    rw [this, div_self (this ▸ hz)]

/-! ### Survival is zero once someone surely quits -/

lemma survTo_eq_zero_of_one {σ : Fin n → ℕ → ℝ} {j : Fin n} {t K : ℕ} (ht : t < K)
    (h1 : σ j t = 1) : survTo σ K = 0 := by
  rw [survTo]
  refine prod_eq_zero (mem_range.2 ht) (prod_eq_zero (mem_univ j) ?_)
  rw [h1, sub_self]

end Sublevel.Dates
