import Sublevel.Game
import Sublevel.Period.Bridge
import Sublevel.Period.Perturb

/-!
# From bounded dates to a periodic equilibrium

Section 4 of `paper/n_player_periodic_equilibria.tex`.

`MergeWith r β` says that the planned dates of any laws can be merged into
at most `k` blocks at cost `β k` per comparison. `Merge.lean` gives
`β k = 2nW/k` and `Merge16.lean` gives `β k = 8W/k` (`MergeBn.lean`).
`periodic_of_merge` turns a bounded `ε'`-equilibrium and such a merge into a
profile of period `c` whose gains are at most `ε' + 2β`. Every player quits for sure at the last
date of each period. `reachable_of` then moves all quit probabilities into
`(0, 1)`, keeping the period, so that every date is reached with positive
probability, at the price of any positive slack.
-/

namespace Sublevel.Periodic

open Finset Dates

variable {n : ℕ}

lemma isLaw_lawOf {N : ℕ} {s : ℕ → ℝ} (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) :
    (∀ x, 0 ≤ lawOf N s x) ∧ ∑ x, lawOf N s x = 1 :=
  isLaws_lawsOf (n := 1) (N := N) (σ := fun _ ↦ s) (fun _ ↦ hs) 0

lemma lawOf_congr {N : ℕ} {s s' : ℕ → ℝ} (h : ∀ t < N, s t = s' t) :
    lawOf N s = lawOf N s' := by
  funext x
  have hp : ∀ m ≤ N, ∏ u ∈ range m, (1 - s u) = ∏ u ∈ range m, (1 - s' u) := fun m hm ↦
    prod_congr rfl fun u hu ↦ by rw [h u (by simp at hu; omega)]
  simp only [lawOf]
  split_ifs with hx
  · rw [h x hx, hp x hx.le]
  · rw [hp N le_rfl]

lemma isLaws_push' {N c : ℕ} {L : Laws n N} (hL : IsLaws L) (φ : Fin (N + 1) → Fin (c + 1)) :
    IsLaws (push φ L) := fun j ↦
  ⟨fun _ ↦ sum_nonneg fun x _ ↦ (hL j).1 x, by
    simp only [push]
    rw [Finset.sum_fiberwise univ φ (L j)]
    exact (hL j).2⟩

/-- Planned dates of any laws can be merged into at most `k` blocks, each
comparison of Section 4 costing at most `β k`. -/
def MergeWith (r : Finset (Fin n) → E n) (β : ℕ → ℝ) : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ {N : ℕ}, 0 < N → ∀ {L : Laws n N}, IsLaws L →
    ∃ c, 0 < c ∧ c ≤ k ∧ ∃ (φ : Fin (N + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (N + 1)),
      (∀ x, φ x = Fin.last c ↔ x = Fin.last N) ∧
      (∀ i, |dpay r (push φ L) i - dpay r L i| ≤ β k) ∧
      (∀ i D, |dpay r (Function.update (push φ L) i (point D)) i -
               dpay r (Function.update L i (point (rep D))) i| ≤ β k)

/-- Section 4, merging: a bounded `ε'`-equilibrium whose planned dates are
merged into `c` blocks at cost `β` per comparison gives a profile of
period `c` with gains at most `ε' + 2β`. -/
lemma periodic_of_merge (r : Finset (Fin n) → E n) {β : ℝ} {ε' : ℝ}
    {σ : Profile n} (hσ : IsProfile σ) {T : ℕ} (hT : ∀ i, σ i T = 1) (heq : IsEpsEq r ε' σ)
    (hn : ∀ i : Fin n, ∃ j, j ≠ i)
    {c : ℕ} (hc0 : 0 < c) (φ : Fin (T + 1 + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (T + 1 + 1))
    (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last (T + 1))
    (hpres : ∀ i, |dpay r (push φ (lawsOf (T + 1) σ)) i - dpay r (lawsOf (T + 1) σ) i| ≤ β)
    (hdev : ∀ i D, |dpay r (Function.update (push φ (lawsOf (T + 1) σ)) i (point D)) i -
      dpay r (Function.update (lawsOf (T + 1) σ) i (point (rep D))) i| ≤ β) :
    ∃ σ' : Profile n, IsProfile σ' ∧ (∀ i t, σ' i (t + c) = σ' i t) ∧
      (∀ j, σ' j (c - 1) = 1) ∧ IsEpsEq r (ε' + 2 * β) σ' := by
  classical
  have hv : Sem.Valid σ := hσ
  set L := lawsOf (T + 1) σ with hLdef
  have hsN : ∀ j, L j (Fin.last (T + 1)) = 0 := by
    intro j
    simp only [L, lawsOf, lawOf, Fin.val_last, lt_irrefl, if_false]
    exact prod_eq_zero (mem_range.2 (Nat.lt_succ_self T)) (by rw [hT j, sub_self])
  set L' := push φ L with hL'def
  have hL' : IsLaws L' := isLaws_push' (isLaws_lawsOf hv) φ
  have hL'last : ∀ j, L' j (Fin.last c) = 0 := by
    intro j
    have hf : univ.filter (fun x ↦ φ x = Fin.last c) = {Fin.last (T + 1)} := by
      ext x; simp [hlast]
    simp only [L', push, hf, sum_singleton, hsN]
  set σ' : Profile n := fun j t ↦ condSeq (L' j) (t % c) with hσ'def
  have hv' : Sem.Valid σ' := fun j t ↦ condSeq_mem (hL' j).1 _
  have hone : ∀ j, σ' j (c - 1) = 1 := by
    intro j
    simp only [σ', Nat.mod_eq_of_lt (show c - 1 < c by omega)]
    exact condSeq_last (hL'last j) hc0
  have hlaw' : lawsOf c σ' = L' := by
    funext j
    simp only [lawsOf]
    rw [lawOf_congr (s' := condSeq (L' j)) fun t ht ↦ by simp [σ', Nat.mod_eq_of_lt ht]]
    exact lawOf_condSeq (hL' j).1 (hL' j).2 (hL'last j)
  refine ⟨σ', hv', fun i t ↦ by simp [σ', Nat.add_mod_right], hone, ?_⟩
  intro i τ hτ
  obtain ⟨j, hj⟩ := hn i
  have hdv : Sem.Valid (Function.update σ' i τ) := Sem.valid_update hv' hτ
  have hz : Sem.survTo (Function.update σ' i τ) c = 0 :=
    survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega)
      (by rw [Function.update_of_ne hj]; exact hone j)
  have hz' : Sem.survTo σ' c = 0 := survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega) (hone j)
  rw [deviate, payoff_eq_sem, payoff_eq_sem, payoff_eq_dpay r hdv hz, payoff_eq_dpay r hv' hz',
    lawsOf_update, hlaw']
  refine dpay_update_le r L' i (isLaw_lawOf hτ).1 (isLaw_lawOf hτ).2 fun x ↦ ?_
  have h1 := (abs_le.1 (hdev i x)).2
  have h3 := (abs_le.1 (hpres i)).1
  have hτx := dateSeq_mem (N := T + 1) (rep x)
  have hd := heq i (dateSeq (T + 1) (rep x)) hτx
  have hzz : Sem.survTo (Function.update σ i (dateSeq (T + 1) (rep x))) (T + 1) = 0 :=
    survTo_eq_zero_of_one (j := j) (t := T) (Nat.lt_succ_self T)
      (by rw [Function.update_of_ne hj]; exact hT j)
  have hzσ : Sem.survTo σ (T + 1) = 0 :=
    survTo_eq_zero_of_one (j := j) (t := T) (Nat.lt_succ_self T) (hT j)
  rw [deviate, payoff_eq_sem, payoff_eq_sem, payoff_eq_dpay r (Sem.valid_update hv hτx) hzz,
    payoff_eq_dpay r hv hzσ, lawsOf_update, lawOf_dateSeq] at hd
  linarith

/-- The constant bounding every payoff. -/
noncomputable def bigM (r : Finset (Fin n) → E n) : ℝ := ∑ S, ∑ i, |r S i|

lemma le_bigM (r : Finset (Fin n) → E n) (S : Finset (Fin n)) (i : Fin n) : |r S i| ≤ bigM r :=
  (single_le_sum (f := fun i ↦ |r S i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun S ↦ ∑ i, |r S i|) (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mem_univ S))

lemma bigM_nonneg (r : Finset (Fin n) → E n) : 0 ≤ bigM r :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Section 4, reachability: perturb the quit probabilities into `(0, 1)`. -/
lemma reachable_of (r : Finset (Fin n) → E n) {c : ℕ} (hc : 0 < c) {σ' : Profile n}
    (hσ' : IsProfile σ') (hper : ∀ i t, σ' i (t + c) = σ' i t) (hone : ∀ j, σ' j (c - 1) = 1)
    (hn : ∀ i : Fin n, ∃ j, j ≠ i) {ε₁ ε : ℝ} (heq : IsEpsEq r ε₁ σ') (hlt : ε₁ < ε) :
    ∃ σ : Profile n, IsProfile σ ∧ (∀ i t, σ i (t + c) = σ i t) ∧ (∀ i t, 0 < σ i t ∧ σ i t < 1) ∧
      IsEpsEq r ε σ := by
  have hv' : Sem.Valid σ' := hσ'
  set M := bigM r
  have hM0 : 0 ≤ M := bigM_nonneg r
  set K : ℝ := 4 * M * c * n
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := min 1 ((ε - ε₁) / (K + 1))
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hKδ : K * δ < ε - ε₁ := by
    have h1 : δ ≤ (ε - ε₁) / (K + 1) := min_le_right _ _
    have h2 : K * δ ≤ K * ((ε - ε₁) / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * ((ε - ε₁) / (K + 1)) < ε - ε₁ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  set σ : Profile n := fun j t ↦ δ / 2 + (1 - δ) * σ' j t with hσdef
  have hrange : ∀ j t, 0 < σ j t ∧ σ j t < 1 := by
    intro j t
    have a := (hσ' j t).1
    have b := (hσ' j t).2
    have c1 : 0 ≤ (1 - δ) * σ' j t := mul_nonneg (by linarith) a
    have c2 : (1 - δ) * σ' j t ≤ 1 - δ := by nlinarith
    simp only [σ]
    constructor <;> linarith
  have hv : Sem.Valid σ := fun j t ↦ ⟨(hrange j t).1.le, (hrange j t).2.le⟩
  have hdiff : ∀ j t, |σ' j t - σ j t| ≤ δ := by
    intro j t
    have a := (hσ' j t).1
    have b := (hσ' j t).2
    simp only [σ]
    rw [abs_le]
    constructor <;> nlinarith
  -- the sum of differences over the first period
  have hsum : ∀ ρ ρ' : Profile n, (∀ j t, |ρ j t - ρ' j t| ≤ δ) →
      2 * M * ∑ t ∈ range c, ∑ j, |ρ j t - ρ' j t| ≤ K * δ / 2 := by
    intro ρ ρ' h
    have : ∑ t ∈ range c, ∑ j, |ρ j t - ρ' j t| ≤ c * (n * δ) := by
      calc ∑ t ∈ range c, ∑ j, |ρ j t - ρ' j t| ≤ ∑ _t ∈ range c, ∑ _j : Fin n, δ :=
            sum_le_sum fun t _ ↦ sum_le_sum fun j _ ↦ h j t
        _ = c * (n * δ) := by simp
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * M)
    simp only [K]
    nlinarith
  refine ⟨σ, hv, fun i t ↦ by simp [σ, hper], hrange, ?_⟩
  intro i τ hτ
  obtain ⟨j, hj⟩ := hn i
  have hz : Sem.survTo (Function.update σ' i τ) c = 0 :=
    survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega)
      (by rw [Function.update_of_ne hj]; exact hone j)
  have hz' : Sem.survTo σ' c = 0 := survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega) (hone j)
  have hA := Sem.abs_payoff_sub_le r (Sem.valid_update hv' hτ (i := i)) (Sem.valid_update hv hτ (i := i))
    (le_bigM r) c hz i
  have hB := Sem.abs_payoff_sub_le r hv' hv (le_bigM r) c hz' i
  have hA' := hsum (Function.update σ' i τ) (Function.update σ i τ) (by
    intro l t
    by_cases hl : l = i
    · subst hl; simp; exact hδ0.le
    · simp only [Function.update_of_ne hl]; exact hdiff l t)
  have hB' := hsum σ' σ hdiff
  have hd := heq i τ hτ
  rw [deviate, payoff_eq_sem, payoff_eq_sem] at hd
  rw [deviate, payoff_eq_sem, payoff_eq_sem]
  have a1 := (abs_le.1 (hA.trans hA')).1
  have b1 := (abs_le.1 (hB.trans hB')).2
  linarith

end Sublevel.Periodic
