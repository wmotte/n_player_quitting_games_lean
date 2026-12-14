import Sublevel.Semantics.Series

/-!
# Normalization of the payoff table

Subtract each player's solitary quit payoff `r {i} i` from row `i`
(including `r ∅ i`) and divide by `scale r = ∑_S ∑_i |r S i - r {i} i|`.
Every entry of the result `normTab r` lies in `[-1, 1]` when `scale r > 0`,
and solitary quitting pays zero. Because the masses of a profile sum to one,
every payoff transforms by the same affine map
`payoff r σ i = scale r * payoff (normTab r) σ i + r {i} i`, so all
unilateral gains scale by `1 / scale r`. If `scale r = 0`, every payoff of
player `i` equals `r {i} i`.

The paper divides by the maximal absolute entry. Any positive bound on the
entries serves equally, and the sum avoids a case split on `n = 0`.
-/

namespace Sublevel.Sem

open Finset

variable {n : ℕ} (r : Finset (Fin n) → E n)

/-- The normalizing constant. -/
noncomputable def scale : ℝ := ∑ S, ∑ i, |r S i - r {i} i|

/-- The normalized table. -/
noncomputable def normTab : Finset (Fin n) → E n := fun S i ↦ (r S i - r {i} i) / scale r

lemma scale_nonneg : 0 ≤ scale r :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _

lemma le_scale (S : Finset (Fin n)) (i : Fin n) : |r S i - r {i} i| ≤ scale r :=
  (single_le_sum (f := fun j ↦ |r S j - r {j} j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)).trans
    (single_le_sum (f := fun T ↦ ∑ j, |r T j - r {j} j|)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ S))

lemma normTab_affine (S : Finset (Fin n)) (i : Fin n) :
    r S i = scale r * normTab r S i + r {i} i := by
  rcases (scale_nonneg r).eq_or_lt with h | h
  · have h0 : |r S i - r {i} i| ≤ 0 := h ▸ le_scale r S i
    have : r S i - r {i} i = 0 := abs_nonpos_iff.1 h0
    rw [← h, zero_mul]; linarith
  · simp only [normTab]
    rw [mul_div_cancel₀ _ h.ne']; ring

lemma normTab_bound (h : 0 < scale r) (S : Finset (Fin n)) (i : Fin n) : |normTab r S i| ≤ 1 := by
  simp only [normTab]
  rw [abs_div, abs_of_pos h, div_le_one h]
  exact le_scale r S i

lemma normTab_solo (i : Fin n) : normTab r {i} i = 0 := by
  simp [normTab]

lemma normTab_guard (h : 0 < scale r) {i j : Fin n} (hle : r {j} i ≤ r {i} i) :
    normTab r {j} i ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) h.le

lemma payoff_normTab {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) (i : Fin n) :
    payoff r σ i = scale r * payoff (normTab r) σ i + r {i} i :=
  payoff_affine r hσ fun S ↦ normTab_affine r S i

end Sublevel.Sem
