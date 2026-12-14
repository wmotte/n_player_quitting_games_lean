import Sublevel.Concrete.Algebra

/-!
# Floor bound and inequality (2) from solo blocks

Let `K` be a set of pairs in `[-1, 1]^{2n}` closed under `prepend r p`, on
which some player always has `Z_i - c_i ≥ μ > 0`, and let `a` be the floors
`a_i = min_K Z_i`. Prepending `N` dates of solo play by `j` at rate `u`
to a point `x ∈ K` gives, for `i ≠ j`,
`c_i - R^j_i = (1-u)^N (x.1_i - R^j_i)` and
`Z_i ≤ max(u J_{ij}, R^j_i) + 2(1-u)^N`, while `c_j = (1-u)^N x.1_j` and
`Z_j ≤ max(0, x.2_j)`. These iterate the exact identity (1) and replace the
paper's series computation for the block followed by a tail. They give the
floor bound `a_i ≤ max(0, R^j_i)` and inequality (2) for every low `j`.
-/

namespace Sublevel.Sem

open Finset Function Sublevel.Concrete

variable {n : ℕ} (r : Finset (Fin n) → E n)

section Iter

variable (hsolo : ∀ i, r {i} i = 0) {j : Fin n} {u : ℝ}
include hsolo

omit hsolo in
lemma iter_fst_other {i : Fin n} (hi : i ≠ j) (N : ℕ) (x : E n × E n) :
    ((prepend r (update (0 : E n) j u))^[N] x).1 i - r {j} i = (1 - u) ^ N * (x.1 i - r {j} i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iterate_succ_apply']
    simp only [prepend]
    rw [show update (0 : E n) j u i = 0 from update_of_ne hi _ _, waitPay_solo_other r hi, pow_succ]
    linear_combination (1 - u) * ih

lemma iter_fst_self (N : ℕ) (x : E n × E n) :
    ((prepend r (update (0 : E n) j u))^[N] x).1 j = (1 - u) ^ N * x.1 j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iterate_succ_apply']
    simp only [prepend]
    rw [quitPay_solo_self r hsolo, waitPay_solo_self, ih, pow_succ, update_self]
    ring

lemma iter_snd_self (N : ℕ) (x : E n × E n) :
    ((prepend r (update (0 : E n) j u))^[N] x).2 j ≤ max 0 (x.2 j) := by
  induction N with
  | zero => exact le_max_right _ _
  | succ N ih =>
    rw [iterate_succ_apply']
    simp only [prepend]
    rw [quitPay_solo_self r hsolo, waitPay_solo_self]
    exact max_le (le_max_left _ _) ih

lemma iter_snd_other (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {i : Fin n} (hi : i ≠ j) (N : ℕ)
    (x : E n × E n) (hx : x.2 i ≤ 1) (hR : -1 ≤ r {j} i) :
    ((prepend r (update (0 : E n) j u))^[N] x).2 i - max (u * r {i, j} i) (r {j} i) ≤ (1 - u) ^ N * 2 := by
  set m := max (u * r {i, j} i) (r {j} i)
  have hm1 : u * r {i, j} i ≤ m := le_max_left _ _
  have hm2 : r {j} i ≤ m := le_max_right _ _
  induction N with
  | zero => simp only [iterate_zero, id_eq, pow_zero]; linarith
  | succ N ih =>
    rw [iterate_succ_apply']
    simp only [prepend]
    rw [quitPay_solo_other r hsolo hi, waitPay_solo_other r hi]
    have hq : 0 ≤ (1 - u) ^ N := pow_nonneg (sub_nonneg.2 hu1) N
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hu1)
    have h2 := mul_le_mul_of_nonneg_left hm2 hu0
    rw [pow_succ]
    refine sub_le_iff_le_add.2 (max_le ?_ ?_)
    · nlinarith
    · nlinarith

end Iter

/-! ### The abstract hull -/

variable {r} {K : Set (E n × E n)}
  (hb : ∀ S i, |r S i| ≤ 1) (hsolo : ∀ i, r {i} i = 0)
  (hKb : ∀ x ∈ K, ∀ i, |x.1 i| ≤ 1 ∧ |x.2 i| ≤ 1)
  (hKp : ∀ x ∈ K, ∀ p, IsRate p → prepend r p x ∈ K)

include hKp in
lemma iter_mem {p : E n} (hp : IsRate p) {x : E n × E n} (hx : x ∈ K) (N : ℕ) :
    (prepend r p)^[N] x ∈ K := by
  induction N with
  | zero => exact hx
  | succ N ih => rw [iterate_succ_apply']; exact hKp _ ih p hp

include hb hsolo hKb hKp in
/-- The floor bound `a_i ≤ max(0, R^j_i)`. -/
lemma floor_bound_of {a : E n} (floor_le : ∀ x ∈ K, ∀ i, a i ≤ x.2 i)
    (floor_attained : ∀ i, ∃ x ∈ K, x.2 i = a i) :
    ∀ i j, i ≠ j → a i ≤ max 0 (r {j} i) := by
  intro i j hij
  obtain ⟨x, hx, -⟩ := floor_attained i
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set u := min 1 (η / 2)
  have hu0 : 0 < u := lt_min zero_lt_one (by linarith)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ≤ η / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by linarith)
    (show 1 - u < 1 by linarith)
  have hy := iter_mem hKp (solo_isRate j hu0.le hu1) hx N
  have h1 := floor_le _ hy i
  have h2 := iter_snd_other r hsolo hu0.le hu1 hij N x (abs_le.1 (hKb x hx i).2).2
    (abs_le.1 (hb {j} i)).1
  have hJ : u * r {i, j} i ≤ η / 2 := by
    have := (abs_le.1 (hb {i, j} i)).2
    nlinarith
  have hmax : max (u * r {i, j} i) (r {j} i) ≤ max 0 (r {j} i) + η / 2 :=
    max_le (by linarith [le_max_left 0 (r {j} i)]) (by linarith [le_max_right 0 (r {j} i)])
  linarith

include hb hsolo hKb hKp in
/-- Inequality (2) for every low player. -/
lemma low_ineq_of {μ : ℝ} (hμ : 0 < μ) (hgap : ∀ x ∈ K, ∃ i, μ ≤ x.2 i - x.1 i) {a : E n}
    (floor_attained : ∀ i, ∃ x ∈ K, x.2 i = a i) :
    ∀ j, a j ≤ 0 → ∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ i, i ≠ j ∧ r {j} i < u * r {i, j} i := by
  intro j hj u hu
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv0, hv1, hv⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧
      ∀ i, i ≠ j → max (v * r {i, j} i) (r {j} i) ≤ r {j} i + μ / 4 := by
    rcases hu.1.eq_or_lt with h0 | hpos
    · subst h0
      refine ⟨min 1 (μ / 4), lt_min zero_lt_one (by linarith), min_le_left _ _, fun i hi ↦ ?_⟩
      have hR : 0 ≤ r {j} i := by simpa using hcon i hi
      have hJ := (abs_le.1 (hb {i, j} i)).2
      have hv4 : min 1 (μ / 4) ≤ μ / 4 := min_le_right _ _
      have hv0 : 0 ≤ min 1 (μ / 4) := le_min zero_le_one (by linarith)
      refine max_le ?_ (by linarith)
      nlinarith
    · exact ⟨u, hpos, hu.2, fun i hi ↦ by rw [max_eq_right (hcon i hi)]; linarith⟩
  obtain ⟨x, hx, hxa⟩ := floor_attained j
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < μ / 8 by linarith)
    (show 1 - v < 1 by linarith)
  have hq : 0 ≤ (1 - v) ^ N := pow_nonneg (by linarith) N
  have hy := iter_mem hKp (solo_isRate j hv0.le hv1) hx N
  obtain ⟨i, hi⟩ := hgap _ hy
  by_cases hij : i = j
  · subst hij
    have h1 := iter_snd_self r hsolo (j := i) (u := v) N x
    rw [hxa, max_eq_left hj] at h1
    have h2 := iter_fst_self r hsolo (j := i) (u := v) N x
    have h3 := (abs_le.1 (hKb x hx i).1).1
    nlinarith
  · have h1 := iter_snd_other r hsolo hv0.le hv1 hij N x (abs_le.1 (hKb x hx i).2).2
      (abs_le.1 (hb {j} i)).1
    have h2 := iter_fst_other r (u := v) hij N x
    have h3 := (abs_le.1 (hKb x hx i).1).1
    have h4 := (abs_le.1 (hb {j} i)).2
    have h5 := hv i hij
    have h6 : (1 - v) ^ N * (x.1 i - r {j} i) ≥ (1 - v) ^ N * (-2) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    linarith

end Sublevel.Sem
