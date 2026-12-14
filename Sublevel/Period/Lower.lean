import Sublevel.Game
import Sublevel.Period.LowerAux

/-!
# A lower bound on the shortest period

Theorem 2 (lower half) and Section 5 of
`paper/n_player_periodic_equilibria.tex`. The three original players
`lowO hn 0`, `lowO hn 1`, `lowO hn 2` play the cyclic game of the paper, with
indices read in `Fin 3`. A nonempty coalition pays an original player with
own, next and previous indicators `X`, `A`, `B` the amount
`lowRow d X A B = X (A - B) + (1 - X) d (1 - 2A + B + AB)`. This polynomial
reproduces the table of the paper and ignores additional quitters. Perpetual
waiting pays `-d`. Each additional player receives `-1` on joining the first
quitting coalition and `0` otherwise.

`low_main` derives, for a periodic profile with period `ℓ` and
`200 ε ℓ ≤ 10⁻⁴` in which no deviation gains more than `2ε`, the hypotheses
of `low_core`, which refutes them. `period_lower` maps the table to `[0, 1]`
and concludes `ℓ > 1 / (2 · 10⁶ ε)`.
-/

namespace Sublevel.Sem

open Finset Function Sublevel.Concrete

variable {n : ℕ}

/-! ### The game -/

/-- `1` if `k` belongs to `S`, else `0`. -/
def lowI (S : Finset (Fin n)) (k : Fin n) : ℝ := if k ∈ S then 1 else 0

/-- `1` if `K ⊆ S`, else `0`. -/
def lowJ (K S : Finset (Fin n)) : ℝ := if K ⊆ S then 1 else 0

/-- Payoff of an original player from a nonempty first coalition, given its
own indicator `X` and the indicators `A` and `B` of the next and previous
original players. -/
def lowRow (d X A B : ℝ) : ℝ := X * (A - B) + (1 - X) * d * (1 - 2 * A + B + A * B)

/-- The original player `j` as a player of the `n`-player game. -/
def lowO (hn : 3 ≤ n) (j : Fin 3) : Fin n := Fin.castLE hn j

/-- The additional players. -/
def lowExt (n : ℕ) : Finset (Fin n) := univ.filter fun k ↦ ¬ k.val < 3

/-- The cyclic game of Section 5 with the additional players, in the original
payoff units. -/
def lowTable (hn : 3 ≤ n) (d : ℝ) : Finset (Fin n) → E n := fun S k ↦
  if hk : k.val < 3 then
    (if S = ∅ then -d else
      lowRow d (lowI S k) (lowI S (lowO hn (⟨k.val, hk⟩ + 1)))
        (lowI S (lowO hn (⟨k.val, hk⟩ - 1))))
  else -lowI S k

/-- The game of Section 5 mapped to the unit payoff cube, for the tolerance `ε`. -/
noncomputable def lowGame (hn : 3 ≤ n) (ε : ℝ) : Finset (Fin n) → E n := fun S k ↦
  (lowTable hn (200 * ε) S k + 1) / 2

lemma low_sum_prob_J (p : E n) (K : Finset (Fin n)) :
    ∑ S, prob p S * lowJ K S = ∏ k ∈ K, p k :=
  low_sum_prob_sub p K

section Game

variable (hn : 3 ≤ n)

lemma lowO_inj {i j : Fin 3} (h : lowO hn i = lowO hn j) : i = j := by
  ext; simpa [lowO, Fin.ext_iff] using h

lemma lowO_distinct (j : Fin 3) :
    lowO hn j ≠ lowO hn (j + 1) ∧ lowO hn j ≠ lowO hn (j - 1) ∧
      lowO hn (j + 1) ≠ lowO hn (j - 1) := by
  have key : j ≠ j + 1 ∧ j ≠ j - 1 ∧ j + 1 ≠ j - 1 := by fin_cases j <;> decide
  exact ⟨fun h ↦ key.1 (lowO_inj hn h), fun h ↦ key.2.1 (lowO_inj hn h),
    fun h ↦ key.2.2 (lowO_inj hn h)⟩

lemma lowO_ne_ext {k : Fin n} (hk : k ∈ lowExt n) (j : Fin 3) : k ≠ lowO hn j := by
  rintro rfl
  simp [lowExt, lowO] at hk
  have := j.isLt
  omega

lemma lowTable_orig (d : ℝ) (j : Fin 3) (S : Finset (Fin n)) :
    lowTable hn d S (lowO hn j) = if S = ∅ then -d else
      lowRow d (lowI S (lowO hn j)) (lowI S (lowO hn (j + 1))) (lowI S (lowO hn (j - 1))) := by
  have hk : (lowO hn j).val < 3 := j.isLt
  unfold lowTable
  rw [dif_pos hk]
  rfl

lemma lowTable_ext (d : ℝ) {k : Fin n} (hk : k ∈ lowExt n) (S : Finset (Fin n)) :
    lowTable hn d S k = -lowI S k := by
  have : ¬ k.val < 3 := (mem_filter.1 hk).2
  unfold lowTable
  rw [dif_neg this]

lemma lowTable_bound {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (S : Finset (Fin n)) (k : Fin n) :
    -1 ≤ lowTable hn d S k ∧ lowTable hn d S k ≤ 1 := by
  unfold lowTable
  split_ifs with hk hS
  · constructor <;> linarith
  · unfold lowRow lowI
    split_ifs <;> refine ⟨?_, ?_⟩ <;> nlinarith
  · unfold lowI
    split_ifs <;> norm_num

/-- An original player that does not quit receives at least `-d`. -/
lemma lowTable_ge {d : ℝ} (hd0 : 0 ≤ d) (j : Fin 3) {S : Finset (Fin n)} (hS : lowO hn j ∉ S) :
    -d ≤ lowTable hn d S (lowO hn j) := by
  rw [lowTable_orig]
  split_ifs
  · exact le_rfl
  · unfold lowRow lowI
    rw [if_neg hS]
    split_ifs <;> nlinarith

lemma low_filter_orig :
    univ.filter (fun k : Fin n ↦ k.val < 3) = {lowO hn 0, lowO hn 1, lowO hn 2} := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, lowO,
    Fin.val_castLE]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  omega

lemma low_prod_split (g : Fin n → ℝ) :
    ∏ k, g k = g (lowO hn 0) * g (lowO hn 1) * g (lowO hn 2) * ∏ k ∈ lowExt n, g k := by
  rw [← prod_filter_mul_prod_filter_not univ (fun k : Fin n ↦ k.val < 3), low_filter_orig hn]
  have h01 : lowO hn 0 ∉ ({lowO hn 1, lowO hn 2} : Finset (Fin n)) := by
    simp [lowO, Fin.ext_iff]
  have h12 : lowO hn 1 ≠ lowO hn 2 := by simp [lowO, Fin.ext_iff]
  rw [prod_insert h01, prod_pair h12, lowExt]
  ring

lemma low_rot (g : Fin 3 → ℝ) (j : Fin 3) : g 0 * g 1 * g 2 = g j * g (j + 1) * g (j - 1) := by
  fin_cases j
  · rfl
  · show _ = g 1 * g 2 * g 0; ring
  · show _ = g 2 * g 0 * g 1; ring

/-- The one-date expectation of an original player's payoff. -/
lemma low_stop_orig (d : ℝ) (p : E n) (j : Fin 3) :
    lowStop p (fun S ↦ lowTable hn d S (lowO hn j)) =
      p (lowO hn j) * (p (lowO hn (j + 1)) - p (lowO hn (j - 1))) +
      (1 - p (lowO hn j)) * d * (1 - 2 * p (lowO hn (j + 1)) + p (lowO hn (j - 1)) +
        p (lowO hn (j + 1)) * p (lowO hn (j - 1))) - d * prob p ∅ := by
  obtain ⟨hxa, hxb, hab⟩ := lowO_distinct hn j
  set x := lowO hn j
  set a := lowO hn (j + 1)
  set b := lowO hn (j - 1)
  have hrow : ∀ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅),
      prob p S * lowTable hn d S x = prob p S * lowRow d (lowI S x) (lowI S a) (lowI S b) :=
    fun S hS ↦ by rw [lowTable_orig, if_neg (mem_filter.1 hS).2]
  have hR0 : lowRow d (lowI ∅ x) (lowI ∅ a) (lowI ∅ b) = d := by simp [lowRow, lowI]
  have h1 : lowStop p (fun S ↦ lowTable hn d S x) =
      ∑ S, prob p S * lowRow d (lowI S x) (lowI S a) (lowI S b) - prob p ∅ * d := by
    rw [lowStop, sum_congr rfl hrow, filter_ne', sum_erase_eq_sub (mem_univ _), hR0]
  have key : ∀ S, prob p S * lowRow d (lowI S x) (lowI S a) (lowI S b) =
      d * prob p S - d * (prob p S * lowJ {x} S) - 2 * d * (prob p S * lowJ {a} S) +
      d * (prob p S * lowJ {b} S) + (1 + 2 * d) * (prob p S * lowJ {x, a} S) -
      (1 + d) * (prob p S * lowJ {x, b} S) + d * (prob p S * lowJ {a, b} S) -
      d * (prob p S * lowJ {x, a, b} S) := by
    intro S
    unfold lowRow lowI lowJ
    by_cases hx : x ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [hx, ha, hb, insert_subset_iff] <;> ring
  have hxab : x ∉ ({a, b} : Finset (Fin n)) := by simp [hxa, hxb]
  rw [h1, sum_congr rfl fun S _ ↦ key S]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, low_sum_prob_J, sum_prob,
    prod_singleton]
  rw [prod_insert hxab, prod_pair hxa, prod_pair hxb, prod_pair hab]
  ring

/-! ### Waiting forever -/

variable {σ : Fin n → ℕ → ℝ}

/-- The probability that some additional player quits at date `t`. -/
def lowEx (σ : Fin n → ℕ → ℝ) (t : ℕ) : ℝ := 1 - ∏ k ∈ lowExt n, (1 - σ k t)

lemma lowEx_unit (hσ : Valid σ) : lowUnit (lowEx σ) := by
  intro t
  have h0 : 0 ≤ ∏ k ∈ lowExt n, (1 - σ k t) :=
    prod_nonneg fun k _ ↦ sub_nonneg.2 (hσ k t).2
  have h1 : ∏ k ∈ lowExt n, (1 - σ k t) ≤ 1 :=
    prod_le_one (fun k _ ↦ sub_nonneg.2 (hσ k t).2) fun k _ ↦ by linarith [(hσ k t).1]
  constructor <;> unfold lowEx <;> linarith

lemma low_prob_wait (j : Fin 3) (t : ℕ) :
    prob (rates (update σ (lowO hn j) fun _ ↦ 0) t) ∅ =
      (1 - σ (lowO hn (j + 1)) t) * (1 - σ (lowO hn (j - 1)) t) * (1 - lowEx σ t) := by
  obtain ⟨hxa, hxb, hab⟩ := lowO_distinct hn j
  have h : prob (rates (update σ (lowO hn j) fun _ ↦ 0) t) ∅ =
      ∏ k, (1 - update σ (lowO hn j) (fun _ ↦ 0) k t) := by simp [prob, rates]
  rw [h, low_prod_split hn, low_rot (fun i ↦ 1 - update σ (lowO hn j) (fun _ ↦ 0) (lowO hn i) t) j]
  simp only [update_self, update_of_ne hxa.symm, update_of_ne hxb.symm, sub_zero, one_mul]
  have : ∏ k ∈ lowExt n, (1 - update σ (lowO hn j) (fun _ ↦ 0) k t) =
      ∏ k ∈ lowExt n, (1 - σ k t) :=
    prod_congr rfl fun k hk ↦ by rw [update_of_ne (lowO_ne_ext hn hk j)]
  rw [this, lowEx, sub_sub_cancel]

lemma low_survTo_wait (j : Fin 3) (t : ℕ) :
    survTo (update σ (lowO hn j) fun _ ↦ 0) t =
      lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t := by
  unfold survTo lowU
  refine prod_congr rfl fun s _ ↦ ?_
  rw [prod_eq_prob, low_prob_wait]

lemma low_stop_wait (d : ℝ) (j : Fin 3) (t : ℕ) :
    lowStop (rates (update σ (lowO hn j) fun _ ↦ 0) t) (fun S ↦ lowTable hn d S (lowO hn j)) =
      d * lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t := by
  obtain ⟨hxa, hxb, hab⟩ := lowO_distinct hn j
  rw [low_stop_orig, low_prob_wait]
  simp only [rates, update_self, update_of_ne hxa.symm, update_of_ne hxb.symm]
  unfold lowA
  ring

lemma low_valid_wait (hσ : Valid σ) (k : Fin n) : Valid (update σ k fun _ ↦ 0) :=
  valid_update hσ fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- Perpetual waiting by an original player, over one period. -/
lemma low_wait_identity [NeZero n] (hσ : Valid σ) {ℓ : ℕ} (hper : ∀ i t, σ i (t + ℓ) = σ i t)
    (d : ℝ) (j : Fin 3) :
    payoff (lowTable hn d) (update σ (lowO hn j) fun _ ↦ 0) (lowO hn j) *
        (1 - lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) ℓ) =
      d * ∑ t ∈ range ℓ, lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s)
        (lowEx σ) t *
        lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t := by
  have hW := low_valid_wait hσ (lowO hn j)
  have hshift : lowShift ℓ (update σ (lowO hn j) fun _ ↦ 0) = update σ (lowO hn j) fun _ ↦ 0 := by
    funext k s
    by_cases hk : k = lowO hn j
    · subst hk; simp [lowShift]
    · simp [lowShift, update_of_ne hk, hper]
  have h := lowE_shift hW (fun S ↦ lowTable hn d S (lowO hn j)) ℓ
  rw [hshift] at h
  rw [payoff_eq_lowE _ hW]
  simp only [low_survTo_wait, low_stop_wait] at h
  rw [mul_sum]
  have : ∀ t ∈ range ℓ,
      lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t *
        (d * lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t) =
      d * (lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t *
        lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t) :=
    fun t _ ↦ by ring
  rw [sum_congr rfl this] at h
  linarith

/-- Perpetual waiting secures `-d` to an original player. -/
lemma low_wait_ge [NeZero n] (hσ : Valid σ) {d : ℝ} (hd0 : 0 ≤ d) (j : Fin 3) :
    -d ≤ payoff (lowTable hn d) (update σ (lowO hn j) fun _ ↦ 0) (lowO hn j) := by
  have hW := low_valid_wait hσ (lowO hn j)
  rw [payoff_eq_lowE _ hW, lowE_congr_zero _ (k := lowO hn j) (fun t ↦ by simp)
    (g := fun S ↦ if lowO hn j ∈ S then -d else lowTable hn d S (lowO hn j))
    (fun S hS ↦ by simp [hS])]
  calc -d = lowE (update σ (lowO hn j) fun _ ↦ 0) (fun _ ↦ -d) := (lowE_const hW _).symm
    _ ≤ _ := lowE_mono hW fun S ↦ by
      split_ifs with h
      · exact le_rfl
      · exact lowTable_ge hn hd0 j h

/-- Perpetual waiting gives an additional player exactly zero. -/
lemma low_wait_ext [NeZero n] (hσ : Valid σ) (d : ℝ) {k : Fin n} (hk : k ∈ lowExt n) :
    payoff (lowTable hn d) (update σ k fun _ ↦ 0) k = 0 := by
  have hW := low_valid_wait hσ k
  rw [payoff_eq_lowE _ hW, lowE_congr_zero _ (k := k) (fun t ↦ by simp) (g := fun _ ↦ 0)
    (fun S hS ↦ by rw [lowTable_ext hn d hk]; simp [lowI, hS]), lowE_const hW]

/-! ### Quitting at a chosen date -/

/-- The payoff of an original player who waits until date `t` and quits then. -/
lemma low_quit_payoff [NeZero n] (hσ : Valid σ) (d : ℝ) (j : Fin 3) (t : ℕ) :
    payoff (lowTable hn d) (update σ (lowO hn j) fun s ↦ if s = t then 1 else 0) (lowO hn j) =
      ∑ s ∈ range t, lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s)
        (lowEx σ) s *
        (d * lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) s) +
      lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) t *
        (σ (lowO hn (j + 1)) t - σ (lowO hn (j - 1)) t) := by
  obtain ⟨hxa, hxb, hab⟩ := lowO_distinct hn j
  set ρ := update σ (lowO hn j) fun s ↦ if s = t then 1 else 0 with hρdef
  have hρ : Valid ρ := valid_update hσ fun s ↦ by split_ifs <;> norm_num
  have hrates : ∀ s < t, rates ρ s = rates (update σ (lowO hn j) fun _ ↦ 0) s := by
    intro s hs
    funext k
    by_cases hk : k = lowO hn j
    · subst hk; simp [rates, ρ, hs.ne]
    · simp [rates, ρ, update_of_ne hk]
  have hsurv : ∀ s ≤ t, survTo ρ s = survTo (update σ (lowO hn j) fun _ ↦ 0) s := by
    intro s hs
    unfold survTo
    refine prod_congr rfl fun s' hs' ↦ prod_congr rfl fun i _ ↦ ?_
    have := congrFun (hrates s' (lt_of_lt_of_le (mem_range.1 hs') hs)) i
    simp only [rates] at this
    rw [this]
  have hsum : ∑ s ∈ range t, survTo ρ s * lowStop (rates ρ s) (fun S ↦ lowTable hn d S (lowO hn j)) =
      ∑ s ∈ range t, lowU (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s)
        (lowEx σ) s *
        (d * lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) s) :=
    sum_congr rfl fun s hs ↦ by
      rw [hsurv s (mem_range.1 hs).le, hrates s (mem_range.1 hs), low_survTo_wait,
        low_stop_wait]
  have hlast : lowE (lowShift t ρ) (fun S ↦ lowTable hn d S (lowO hn j)) =
      σ (lowO hn (j + 1)) t - σ (lowO hn (j - 1)) t := by
    have hr : rates (lowShift t ρ) 0 = rates ρ t := by funext k; simp [lowShift, rates]
    have hq : rates ρ t (lowO hn j) = 1 := by simp [rates, ρ]
    rw [lowE_cons (valid_lowShift hρ t), hr, low_prob_empty_eq_zero hq, zero_mul, add_zero,
      low_stop_orig, low_prob_empty_eq_zero hq, hq]
    simp only [rates, ρ, update_of_ne hxa.symm, update_of_ne hxb.symm]
    ring
  rw [payoff_eq_lowE _ hρ, lowE_shift hρ _ t, hsum, hlast, hsurv t le_rfl, low_survTo_wait]

/-! ### The total payoff of the original players -/

lemma low_sum_point {d : ℝ} (hd : 0 < d) (S : Finset (Fin n)) :
    (lowTable hn d S (lowO hn 0) + lowTable hn d S (lowO hn 1) + lowTable hn d S (lowO hn 2)) +
      2 * d * ∑ k ∈ lowExt n, lowTable hn d S k ≤ d := by
  have hext : ∑ k ∈ lowExt n, lowTable hn d S k = ∑ k ∈ lowExt n, -lowI S k :=
    sum_congr rfl fun k hk ↦ lowTable_ext hn d hk S
  rw [hext, lowTable_orig, lowTable_orig, lowTable_orig]
  have hG0 : ∑ k ∈ lowExt n, -lowI S k ≤ 0 :=
    sum_nonpos fun k _ ↦ by unfold lowI; split_ifs <;> norm_num
  by_cases hS : S = ∅
  · have h0 : ∑ k ∈ lowExt n, -lowI S k = 0 := by subst hS; simp [lowI]
    simp only [if_pos hS, h0]
    linarith
  simp only [if_neg hS, show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) - 1 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) - 1 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  have hG2 : ∑ k ∈ lowExt n, -lowI S k ≤
      -((1 - lowI S (lowO hn 0)) * (1 - lowI S (lowO hn 1)) * (1 - lowI S (lowO hn 2))) := by
    by_cases h : lowO hn 0 ∈ S ∨ lowO hn 1 ∈ S ∨ lowO hn 2 ∈ S
    · have : (1 - lowI S (lowO hn 0)) * (1 - lowI S (lowO hn 1)) * (1 - lowI S (lowO hn 2)) =
          0 := by rcases h with h | h | h <;> simp [lowI, h]
      rw [this, neg_zero]
      exact hG0
    · push Not at h
      obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 hS
      have hkext : k ∈ lowExt n := by
        by_contra hne
        have hmem : k ∈ univ.filter (fun k : Fin n ↦ k.val < 3) := by
          simp only [lowExt, mem_filter, mem_univ, true_and, not_not] at hne
          simpa using hne
        rw [low_filter_orig hn] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact h.1 hk
        · exact h.2.1 hk
        · exact h.2.2 hk
      rw [← add_sum_erase _ _ hkext]
      have hrest : ∑ x ∈ (lowExt n).erase k, -lowI S x ≤ 0 :=
        sum_nonpos fun k _ ↦ by unfold lowI; split_ifs <;> norm_num
      simp only [lowI, if_pos hk, if_neg h.1, if_neg h.2.1, if_neg h.2.2] at hrest ⊢
      linarith
  have hd0 := hd.le
  unfold lowRow lowI at *
  by_cases h0 : lowO hn 0 ∈ S <;> by_cases h1 : lowO hn 1 ∈ S <;>
    by_cases h2 : lowO hn 2 ∈ S <;> simp only [h0, h1, h2, if_true, if_false] at hG2 ⊢ <;>
    nlinarith

end Game

/-! ### Section 5 -/

/-- Section 5 in the original payoff units: no profile with period `ℓ`,
`200 ε ℓ ≤ 10⁻⁴` and gains at most `2ε` exists. -/
theorem low_main (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε * (2000 * n) ≤ 1)
    {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hper : ∀ i t, σ i (t + ℓ) = σ i t)
    (heq : ∀ k (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
      payoff (lowTable hn (200 * ε)) (update σ k τ) k ≤
        payoff (lowTable hn (200 * ε)) σ k + 2 * ε)
    (hdl : 200 * ε * ℓ ≤ 1 / 10000) : False := by
  haveI : NeZero n := ⟨by omega⟩
  set d := 200 * ε with hd_def
  have hd : 0 < d := by positivity
  have h2ε : 2 * ε = d / 100 := by rw [hd_def]; ring
  set r := lowTable hn d with hr
  have hwait : ∀ k, payoff r (update σ k fun _ ↦ 0) k ≤ payoff r σ k + d / 100 := fun k ↦ by
    rw [← h2ε]; exact heq _ _ fun _ ↦ ⟨le_rfl, zero_le_one⟩
  refine low_core hℓ hd hdl (fun j t ↦ σ (lowO hn j) t) (lowEx σ) (fun k t ↦ hσ _ t)
    (lowEx_unit hσ) (fun j ↦ payoff r σ (lowO hn j) / d) ?_ ?_ ?_ ?_ ?_
  · -- the total payoff of the original players
    have hlin : lowE σ (fun S ↦ (r S (lowO hn 0) + r S (lowO hn 1) + r S (lowO hn 2)) +
        2 * d * ∑ k ∈ lowExt n, r S k) =
        (payoff r σ (lowO hn 0) + payoff r σ (lowO hn 1) + payoff r σ (lowO hn 2)) +
          2 * d * ∑ k ∈ lowExt n, payoff r σ k := by
      rw [lowE_add hσ (fun S ↦ r S (lowO hn 0) + r S (lowO hn 1) + r S (lowO hn 2))
          (fun S ↦ 2 * d * ∑ k ∈ lowExt n, r S k),
        lowE_add hσ (fun S ↦ r S (lowO hn 0) + r S (lowO hn 1)) (fun S ↦ r S (lowO hn 2)),
        lowE_add hσ (fun S ↦ r S (lowO hn 0)) (fun S ↦ r S (lowO hn 1)),
        lowE_mul hσ (2 * d) (fun S ↦ ∑ k ∈ lowExt n, r S k), lowE_sum hσ]
      simp only [payoff_eq_lowE _ hσ]
    have hle : lowE σ (fun S ↦ (r S (lowO hn 0) + r S (lowO hn 1) + r S (lowO hn 2)) +
        2 * d * ∑ k ∈ lowExt n, r S k) ≤ d := by
      calc _ ≤ lowE σ (fun _ ↦ d) := lowE_mono hσ fun S ↦ low_sum_point hn hd S
        _ = d := lowE_const hσ d
    have hext : -(2 * ε * n) ≤ ∑ k ∈ lowExt n, payoff r σ k := by
      have h1 : ∀ k ∈ lowExt n, -(2 * ε) ≤ payoff r σ k := fun k hk ↦ by
        have := heq k (fun _ ↦ 0) fun _ ↦ ⟨le_rfl, zero_le_one⟩
        rw [low_wait_ext hn hσ d hk] at this
        linarith
      have h2 : (lowExt n).card ≤ n := (card_filter_le _ _).trans_eq (by simp)
      have h3 := sum_le_sum h1
      rw [sum_const, nsmul_eq_mul] at h3
      have h4 : ((lowExt n).card : ℝ) ≤ n := by exact_mod_cast h2
      nlinarith
    have h4 : 4 * ε * n ≤ 1 / 500 := by nlinarith
    have hsum : payoff r σ (lowO hn 0) + payoff r σ (lowO hn 1) + payoff r σ (lowO hn 2) ≤
        d * (1002 / 1000) := by
      have := mul_le_mul_of_nonneg_left hext (show 0 ≤ 2 * d by positivity)
      rw [hd_def] at this ⊢
      nlinarith
    show payoff r σ (lowO hn 0) / d + payoff r σ (lowO hn 1) / d + payoff r σ (lowO hn 2) / d ≤ _
    rw [← add_div, ← add_div, div_le_iff₀ hd]
    linarith
  · -- perpetual waiting secures `-d`
    intro j
    have h1 := low_wait_ge hn hσ hd.le j
    have h2 := hwait (lowO hn j)
    show _ ≤ payoff r σ (lowO hn j) / d
    rw [le_div_iff₀ hd]
    linarith
  · -- inequality (4)
    intro j t _
    have hq := heq (lowO hn j) (fun s ↦ if s = t then 1 else 0)
      (fun s ↦ by split_ifs <;> norm_num)
    rw [h2ε, low_quit_payoff hn hσ d j t] at hq
    have hA := low_sum_lowA_ge (a := fun s ↦ σ (lowO hn (j + 1)) s)
      (b := fun s ↦ σ (lowO hn (j - 1)) s) (fun s ↦ hσ _ s) (fun s ↦ hσ _ s) (lowEx_unit hσ) t
    have hs : ∑ s ∈ range t, lowU (fun s ↦ σ (lowO hn (j + 1)) s)
        (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) s *
        (d * lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) s) =
        d * ∑ s ∈ range t, lowU (fun s ↦ σ (lowO hn (j + 1)) s)
          (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) s *
          lowA (fun s ↦ σ (lowO hn (j + 1)) s) (fun s ↦ σ (lowO hn (j - 1)) s) (lowEx σ) s := by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    rw [hs] at hq
    show _ ≤ d * (payoff r σ (lowO hn j) / d + 1 / 100 + 1 - _)
    have hdd : d * (payoff r σ (lowO hn j) / d) = payoff r σ (lowO hn j) := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hA hd.le]
  · -- perpetual waiting over one period
    intro j
    have hid := low_wait_identity hn hσ hper d j
    have h2 := hwait (lowO hn j)
    have hU1 := lowU_le_one (a := fun s ↦ σ (lowO hn (j + 1)) s)
      (b := fun s ↦ σ (lowO hn (j - 1)) s) (fun s ↦ hσ _ s) (fun s ↦ hσ _ s) (lowEx_unit hσ) ℓ
    show _ ≤ _ * (payoff r σ (lowO hn j) / d + 1 / 100)
    have hmul := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hU1)
    rw [hid] at hmul
    refine le_of_mul_le_mul_left ?_ hd
    have hdd : d * (payoff r σ (lowO hn j) / d) = payoff r σ (lowO hn j) := by
      field_simp
    nlinarith
  · -- if no player ever quits, everybody receives `-d`
    intro hu0 he0
    have hz : ∀ k t, t < ℓ → σ k t = 0 := by
      intro k t ht
      by_cases hk : k.val < 3
      · have := hu0 ⟨k.val, hk⟩ t ht
        simpa [lowO] using this
      · have hkext : k ∈ lowExt n := by
          simp only [lowExt, mem_filter, mem_univ, true_and]; exact hk
        have he := he0 t ht
        unfold lowEx at he
        have hprod : ∏ k ∈ lowExt n, (1 - σ k t) ≤ 1 - σ k t := by
          rw [← mul_prod_erase _ _ hkext]
          refine mul_le_of_le_one_right (sub_nonneg.2 (hσ k t).2) ?_
          exact prod_le_one (fun i _ ↦ sub_nonneg.2 (hσ i t).2)
            fun i _ ↦ by linarith [(hσ i t).1]
        linarith [(hσ k t).1]
    have hmod : ∀ k t, σ k t = σ k (t % ℓ) := by
      intro k t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        by_cases ht : t < ℓ
        · rw [Nat.mod_eq_of_lt ht]
        · push Not at ht
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
          rw [show ℓ + s = s + ℓ by ring, hper, Nat.add_mod_right]
          exact ih s (by omega)
    have hσ0 : σ = 0 := by
      funext k t
      rw [hmod, hz k _ (Nat.mod_lt _ hℓ)]
      rfl
    have hP : payoff r σ (lowO hn 0) = -d := by
      rw [payoff_eq_lowE _ hσ, hσ0]
      have hs : ∀ t, lowStop (rates (0 : Fin n → ℕ → ℝ) t)
          (fun S ↦ r S (lowO hn 0)) = 0 := by
        intro t
        refine sum_eq_zero fun S hS ↦ ?_
        obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hS).2
        rw [low_prob_eq_zero (k := k) (by simp [rates]) hk, zero_mul]
      have hinf : survInf (0 : Fin n → ℕ → ℝ) = 1 := by simp [survInf, survTo]
      simp only [lowE, hs, mul_zero, tsum_zero, zero_add, hinf, one_mul]
      rw [hr, lowTable_orig, if_pos rfl]
    show payoff r σ (lowO hn 0) / d = -1
    rw [hP, neg_div, div_self hd.ne']

end Sublevel.Sem

namespace Sublevel

/-- Theorem 2, lower bound: for `n ≥ 3` and `0 < ε ≤ 1 / (2000 n)` there is a
game with payoffs in `[0, 1]` in which every periodic `ε`-equilibrium has
period above `1 / (2 · 10⁶ ε)`. -/
theorem period_lower {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (2000 * n)) :
    ∃ r : Finset (Fin n) → E n, (∀ S i, 0 ≤ r S i ∧ r S i ≤ 1) ∧
      ∀ (σ : Profile n) (ℓ : ℕ), IsProfile σ → IsEpsEq r ε σ → 0 < ℓ →
        (∀ i t, σ i (t + ℓ) = σ i t) → 1 / (2 * 10 ^ 6 * ε) < ℓ := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hε2 : ε * (2000 * n) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hε'
  have hd1 : 200 * ε ≤ 1 / 2 := by nlinarith
  refine ⟨Sem.lowGame hn ε, fun S k ↦ ?_, ?_⟩
  · have := Sem.lowTable_bound hn (d := 200 * ε) (by positivity) hd1 S k
    unfold Sem.lowGame
    constructor <;> linarith [this.1, this.2]
  · intro σ ℓ hσ heq hℓ hper
    by_contra hle
    push Not at hle
    have hdl : 200 * ε * ℓ ≤ 1 / 10000 := by
      rw [le_div_iff₀ (by positivity)] at hle
      nlinarith
    refine Sem.low_main hn hε hε2 hσ hℓ hper (fun k τ hτ ↦ ?_) hdl
    have h := heq k τ hτ
    rw [deviate, payoff_eq_sem, payoff_eq_sem,
      Sem.payoff_affine _ (Sem.valid_update hσ hτ) (r' := Sem.lowTable hn (200 * ε))
        (M := 1 / 2) (k := 1 / 2) (fun S ↦ by unfold Sem.lowGame; ring),
      Sem.payoff_affine _ hσ (r' := Sem.lowTable hn (200 * ε))
        (M := 1 / 2) (k := 1 / 2) (fun S ↦ by unfold Sem.lowGame; ring)] at h
    linarith

end Sublevel
