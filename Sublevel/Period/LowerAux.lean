import Sublevel.Period.Perturb

/-!
# Analytic lemmas for the lower bound on the period

Section 5 of `paper/n_player_periodic_equilibria.tex`, the part that only
concerns finite sequences of probabilities. For one original player `i` of the
cyclic game, `a`, `b` and `e` are the quit probabilities of the next player,
the previous player and the group of additional players. `lowU a b e t` is the
probability that none of them has stopped before date `t`, `lowH a b e t` the
probability of an opposing stop at date `t` and `lowA a b e t` the scaled
payoff of the waiting player from the stops of date `t`.

`low_core` is the contradiction of the section: inequality (4) for a deviation
to each date of a period, the inequality for perpetual waiting and the bound
on the total payoff of the original players are incompatible when
`d * ℓ ≤ 10⁻⁴`.
-/

namespace Sublevel.Sem

open Finset

/-! ### Survival products of three sequences -/

/-- A sequence of probabilities. -/
def lowUnit (c : ℕ → ℝ) : Prop := ∀ t, 0 ≤ c t ∧ c t ≤ 1

/-- Probability that none of three independent sources stops before date `t`. -/
def lowU (a b e : ℕ → ℝ) (t : ℕ) : ℝ := ∏ s ∈ range t, ((1 - a s) * (1 - b s) * (1 - e s))

/-- Probability that at least one of the three sources stops at date `t`. -/
def lowH (a b e : ℕ → ℝ) (t : ℕ) : ℝ := 1 - (1 - a t) * (1 - b t) * (1 - e t)

/-- Scaled payoff of a waiting original player from the stops of date `t`. -/
def lowA (a b e : ℕ → ℝ) (t : ℕ) : ℝ := -a t + 2 * b t + (1 - a t) * (1 - b t) * e t

lemma lowUnit_zero : lowUnit fun _ ↦ 0 := fun _ ↦ ⟨le_rfl, zero_le_one⟩

lemma lowU_zero (a b e : ℕ → ℝ) : lowU a b e 0 = 1 := by simp [lowU]

lemma lowU_succ (a b e : ℕ → ℝ) (t : ℕ) :
    lowU a b e (t + 1) = lowU a b e t * ((1 - a t) * (1 - b t) * (1 - e t)) := by
  rw [lowU, prod_range_succ]; rfl

lemma sum_lowU_lowH (a b e : ℕ → ℝ) (t : ℕ) :
    ∑ s ∈ range t, lowU a b e s * lowH a b e s = 1 - lowU a b e t := by
  have : ∀ s, lowU a b e s * lowH a b e s = lowU a b e s - lowU a b e (s + 1) := by
    intro s; rw [lowU_succ, lowH]; ring
  simp_rw [this]
  rw [sum_range_sub', lowU_zero]

section Seq

variable {a b e : ℕ → ℝ}

lemma low_fac_nonneg (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    0 ≤ (1 - a t) * (1 - b t) * (1 - e t) := by
  obtain ⟨a0, a1⟩ := ha t; obtain ⟨b0, b1⟩ := hb t; obtain ⟨e0, e1⟩ := he t
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

lemma low_fac_le_one (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    (1 - a t) * (1 - b t) * (1 - e t) ≤ 1 := by
  obtain ⟨a0, a1⟩ := ha t; obtain ⟨b0, b1⟩ := hb t; obtain ⟨e0, e1⟩ := he t
  have h1 : (1 - a t) * (1 - b t) ≤ 1 := mul_le_one₀ (by linarith) (by linarith) (by linarith)
  exact mul_le_one₀ h1 (by linarith) (by linarith)

lemma lowU_nonneg (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    0 ≤ lowU a b e t :=
  prod_nonneg fun s _ ↦ low_fac_nonneg ha hb he s

lemma lowU_le_one (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    lowU a b e t ≤ 1 :=
  prod_le_one (fun s _ ↦ low_fac_nonneg ha hb he s) fun s _ ↦ low_fac_le_one ha hb he s

lemma lowU_anti (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) {t t' : ℕ} (h : t ≤ t') :
    lowU a b e t' ≤ lowU a b e t := by
  refine antitone_nat_of_succ_le (fun s ↦ ?_) h
  rw [lowU_succ]
  exact mul_le_of_le_one_right (lowU_nonneg ha hb he s) (low_fac_le_one ha hb he s)

/-- The product of the survival factors is at least one minus the sum of the
rates. -/
lemma one_sub_le_lowU (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    1 - ∑ s ∈ range t, (a s + b s + e s) ≤ lowU a b e t := by
  induction t with
  | zero => simp [lowU_zero]
  | succ t ih =>
    rw [sum_range_succ, lowU_succ]
    obtain ⟨a0, a1⟩ := ha t; obtain ⟨b0, b1⟩ := hb t; obtain ⟨e0, e1⟩ := he t
    have hU0 := lowU_nonneg ha hb he t
    have hU1 := lowU_le_one ha hb he t
    have hf : 1 - (a t + b t + e t) ≤ (1 - a t) * (1 - b t) * (1 - e t) := by
      nlinarith [mul_nonneg (mul_nonneg a0 b0) (sub_nonneg.2 e1), mul_nonneg a0 e0,
        mul_nonneg b0 e0]
    have hc : 0 ≤ a t + b t + e t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hf hU0, mul_nonneg (sub_nonneg.2 hU1) hc]

/-- The product of the survival factors times one plus the sum of the rates is
at most one. -/
lemma lowU_mul_le (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    lowU a b e t * (1 + ∑ s ∈ range t, (a s + b s + e s)) ≤ 1 := by
  induction t with
  | zero => simp [lowU_zero]
  | succ t ih =>
    rw [sum_range_succ, lowU_succ]
    obtain ⟨a0, a1⟩ := ha t; obtain ⟨b0, b1⟩ := hb t; obtain ⟨e0, e1⟩ := he t
    have hC : 0 ≤ ∑ s ∈ range t, (a s + b s + e s) := sum_nonneg fun s _ ↦ by
      have := ha s; have := hb s; have := he s; linarith
    have hf0 := low_fac_nonneg ha hb he t
    have hU0 := lowU_nonneg ha hb he t
    have k1 : 1 + (a t + b t + e t) ≤ (1 + a t) * (1 + b t) * (1 + e t) := by
      nlinarith [mul_nonneg a0 b0, mul_nonneg (mul_nonneg a0 b0) e0, mul_nonneg a0 e0,
        mul_nonneg b0 e0]
    have k2 : (1 - a t) * (1 - b t) * (1 - e t) * ((1 + a t) * (1 + b t) * (1 + e t)) ≤ 1 := by
      have e1' : (1 - a t) * (1 + a t) ≤ 1 := by nlinarith
      have e2' : (1 - b t) * (1 + b t) ≤ 1 := by nlinarith
      have e3' : (1 - e t) * (1 + e t) ≤ 1 := by nlinarith
      have : (1 - a t) * (1 - b t) * (1 - e t) * ((1 + a t) * (1 + b t) * (1 + e t)) =
          ((1 - a t) * (1 + a t)) * ((1 - b t) * (1 + b t)) * ((1 - e t) * (1 + e t)) := by ring
      rw [this]
      have p1 : 0 ≤ (1 - a t) * (1 + a t) := mul_nonneg (by linarith) (by linarith)
      have p2 : 0 ≤ (1 - b t) * (1 + b t) := mul_nonneg (by linarith) (by linarith)
      have p3 : 0 ≤ (1 - e t) * (1 + e t) := mul_nonneg (by linarith) (by linarith)
      exact mul_le_one₀ (mul_le_one₀ e1' p2 e2') p3 e3'
    have hf1 : (1 - a t) * (1 - b t) * (1 - e t) * (1 + (a t + b t + e t)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left k1 hf0).trans k2
    set C := ∑ s ∈ range t, (a s + b s + e s)
    set f := (1 - a t) * (1 - b t) * (1 - e t)
    set c := a t + b t + e t
    have hc : 0 ≤ c := by simp only [c]; linarith
    calc lowU a b e t * f * (1 + (C + c))
        ≤ (lowU a b e t * (1 + C)) * (f * (1 + c)) := by
          nlinarith [mul_nonneg (mul_nonneg hU0 hf0) (mul_nonneg hC hc)]
      _ ≤ 1 * 1 := mul_le_mul ih hf1 (mul_nonneg hf0 (by linarith)) zero_le_one
      _ = 1 := one_mul 1

lemma low_sum_mono {c : ℕ → ℝ} (hc : ∀ s, 0 ≤ c s) {t ℓ : ℕ} (h : t ≤ ℓ) :
    ∑ s ∈ range t, c s ≤ ∑ s ∈ range ℓ, c s :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun s _ _ ↦ hc s

/-- The deviation to each date before `t` loses at most `1 - lowU t` in scaled
units. -/
lemma low_sum_lowA_ge (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) (t : ℕ) :
    -(1 - lowU a b e t) ≤ ∑ s ∈ range t, lowU a b e s * lowA a b e s := by
  rw [← sum_lowU_lowH, ← sum_neg_distrib]
  refine sum_le_sum fun s _ ↦ ?_
  obtain ⟨a0, a1⟩ := ha s; obtain ⟨b0, b1⟩ := hb s; obtain ⟨e0, e1⟩ := he s
  have hU0 := lowU_nonneg ha hb he s
  have hA : -a s ≤ lowA a b e s := by
    unfold lowA
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)) e0]
  have hH : a s ≤ lowH a b e s := by
    unfold lowH
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)) e0]
  nlinarith

/-! ### The three steps of Section 5 for one player -/

/-- A player with scaled payoff at most `0.334` meets an opposing stop within a
period with probability at most `13 d ℓ`. -/
lemma low_step1 (ha : lowUnit a) (hb : lowUnit b) (he : lowUnit e) {ℓ : ℕ} {d y : ℝ}
    (hd : 0 < d) (hy : y ≤ 334 / 1000)
    (H4 : ∀ t < ℓ, lowU a b e t * (a t - b t) ≤ d * (y + 1 / 100 + 1 - lowU a b e t))
    (HW : ∑ t ∈ range ℓ, lowU a b e t * lowA a b e t ≤ (1 - lowU a b e ℓ) * (y + 1 / 100)) :
    1 - lowU a b e ℓ ≤ 13 * (d * ℓ) := by
  have hterm : ∀ t, lowU a b e t * lowH a b e t / 2 - 3 / 2 * (lowU a b e t * (a t - b t)) ≤
      lowU a b e t * lowA a b e t := by
    intro t
    obtain ⟨a0, a1⟩ := ha t; obtain ⟨b0, b1⟩ := hb t; obtain ⟨e0, e1⟩ := he t
    have hU0 := lowU_nonneg ha hb he t
    have h0 : 0 ≤ lowU a b e t * (a t * b t + (1 - a t) * (1 - b t) * e t) :=
      mul_nonneg hU0 (add_nonneg (mul_nonneg a0 b0)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) e0))
    have hid : lowU a b e t * lowA a b e t = lowU a b e t * lowH a b e t / 2 -
        3 / 2 * (lowU a b e t * (a t - b t)) +
        lowU a b e t * (a t * b t + (1 - a t) * (1 - b t) * e t) / 2 := by
      unfold lowA lowH; ring
    linarith
  have hsum1 : (1 - lowU a b e ℓ) / 2 - 3 / 2 * ∑ t ∈ range ℓ, lowU a b e t * (a t - b t) ≤
      ∑ t ∈ range ℓ, lowU a b e t * lowA a b e t := by
    rw [← sum_lowU_lowH, sum_div, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun t _ ↦ hterm t
  have hsum2 : ∑ t ∈ range ℓ, lowU a b e t * (a t - b t) ≤ ℓ * (d * (y + 1 / 100 + 1)) := by
    have : ∑ t ∈ range ℓ, lowU a b e t * (a t - b t) ≤ ∑ t ∈ range ℓ, d * (y + 1 / 100 + 1) :=
      sum_le_sum fun t ht ↦ by
        have := H4 t (mem_range.1 ht); have := lowU_nonneg ha hb he t; nlinarith
    simpa using this
  have hh0 : 0 ≤ 1 - lowU a b e ℓ := by linarith [lowU_le_one ha hb he ℓ]
  have hdl : 0 ≤ d * ℓ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hy hh0, mul_le_mul_of_nonneg_left hy hdl]

/-- If the player `i` with low payoff rarely meets an opposing stop, all rate
sums over a period are small. Here `x`, `a` and `b` are the rates of `i`,
`i + 1` and `i - 1`. The deviation inequality `H4` is that of player `i - 1`,
whose next player is `i` and whose previous player is `i + 1`. -/
lemma low_step2 {x : ℕ → ℝ} (hx : lowUnit x) (ha : lowUnit a) (hb : lowUnit b)
    (he : lowUnit e) {ℓ : ℕ} {d yj : ℝ} (hd : 0 < d) (hdl : d * ℓ ≤ 1 / 10000)
    (hh : 1 - lowU a b e ℓ ≤ 13 * (d * ℓ)) (hyj : yj ≤ 3022 / 1000)
    (H4 : ∀ t < ℓ, lowU x a e t * (x t - a t) ≤ d * (yj + 1 / 100 + 1 - lowU x a e t)) :
    ∑ t ∈ range ℓ, x t + ∑ t ∈ range ℓ, a t + ∑ t ∈ range ℓ, b t + ∑ t ∈ range ℓ, e t
      < 4 / 1000 := by
  have hz := lowUnit_zero
  have hX : ∑ t ∈ range ℓ, (a t + b t + e t) =
      ∑ t ∈ range ℓ, a t + ∑ t ∈ range ℓ, b t + ∑ t ∈ range ℓ, e t := by
    rw [sum_add_distrib, sum_add_distrib]
  have hsa : 0 ≤ ∑ t ∈ range ℓ, a t := sum_nonneg fun t _ ↦ (ha t).1
  have hsb : 0 ≤ ∑ t ∈ range ℓ, b t := sum_nonneg fun t _ ↦ (hb t).1
  have hse : 0 ≤ ∑ t ∈ range ℓ, e t := sum_nonneg fun t _ ↦ (he t).1
  have hsx : 0 ≤ ∑ t ∈ range ℓ, x t := sum_nonneg fun t _ ↦ (hx t).1
  have hdl0 : 0 ≤ d * ℓ := by positivity
  -- all opponents of player `i` together
  have h1 : ∑ t ∈ range ℓ, (a t + b t + e t) ≤ 14 / 10000 := by
    have hm := lowU_mul_le ha hb he ℓ
    have hU : 9987 / 10000 ≤ lowU a b e ℓ := by linarith
    have hX0 : 0 ≤ ∑ t ∈ range ℓ, (a t + b t + e t) := by rw [hX]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hU
      (show 0 ≤ 1 + ∑ t ∈ range ℓ, (a t + b t + e t) by linarith)]
  -- the deviation inequality of player `i - 1`
  have h2 : ∑ t ∈ range ℓ, lowU x a e t * x t ≤ 19 / 10000 := by
    have h := sum_le_sum (s := range ℓ) (f := fun t ↦ lowU x a e t * x t)
      (g := fun t ↦ a t + d * (yj + 1 / 100 + 1)) fun t ht ↦ by
        have h4 := H4 t (mem_range.1 ht)
        have hU0 := lowU_nonneg hx ha he t
        have hU1 := lowU_le_one hx ha he t
        obtain ⟨a0, a1⟩ := ha t
        nlinarith [mul_le_of_le_one_left a0 hU1]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
    have : (ℓ : ℝ) * (d * (yj + 1 / 100 + 1)) ≤ d * ℓ * (4032 / 1000) := by
      nlinarith [mul_le_mul_of_nonneg_left hyj hdl0]
    linarith
  -- the survival of player `i - 1` splits into the own factor and the rest
  have hsplit : ∀ t, lowU x a e t =
      lowU x (fun _ ↦ 0) (fun _ ↦ 0) t * lowU a e (fun _ ↦ 0) t := by
    intro t; unfold lowU; rw [← prod_mul_distrib]
    refine prod_congr rfl fun s _ ↦ ?_
    simp only [sub_zero, mul_one]; ring
  have hR : ∀ t ≤ ℓ, 1 - ∑ t ∈ range ℓ, (a t + b t + e t) ≤ lowU a e (fun _ ↦ 0) t := by
    intro t ht
    have h := one_sub_le_lowU ha he hz t
    simp only [add_zero] at h
    have hm : ∑ s ∈ range t, (a s + e s) ≤ ∑ t ∈ range ℓ, (a t + b t + e t) := by
      refine (low_sum_mono (c := fun s ↦ a s + e s) (fun s ↦ ?_) ht).trans ?_
      · have := ha s; have := he s; linarith
      · exact sum_le_sum fun s _ ↦ by have := hb s; linarith
    linarith
  have hV := sum_lowU_lowH x (fun _ ↦ 0) (fun _ ↦ 0) ℓ
  have hH : ∀ t, lowH x (fun _ ↦ 0) (fun _ ↦ 0) t = x t := fun t ↦ by simp [lowH]
  simp only [hH] at hV
  have hpos : 0 ≤ ∑ t ∈ range ℓ, lowU x (fun _ ↦ 0) (fun _ ↦ 0) t * x t :=
    sum_nonneg fun t _ ↦ mul_nonneg (lowU_nonneg hx hz hz t) (hx t).1
  have h3 : (1 - ∑ t ∈ range ℓ, (a t + b t + e t)) *
      ∑ t ∈ range ℓ, lowU x (fun _ ↦ 0) (fun _ ↦ 0) t * x t ≤
      ∑ t ∈ range ℓ, lowU x a e t * x t := by
    rw [mul_sum]; refine sum_le_sum fun t ht ↦ ?_
    rw [hsplit t]
    have hr := hR t (mem_range.1 ht).le
    have h0 : 0 ≤ lowU x (fun _ ↦ 0) (fun _ ↦ 0) t * x t :=
      mul_nonneg (lowU_nonneg hx hz hz t) (hx t).1
    nlinarith [mul_le_mul_of_nonneg_left hr h0]
  have h4 : 1 - lowU x (fun _ ↦ 0) (fun _ ↦ 0) ℓ ≤ 2 / 1000 := by
    rw [← hV]
    nlinarith [mul_le_mul_of_nonneg_right
      (show 9986 / 10000 ≤ 1 - ∑ t ∈ range ℓ, (a t + b t + e t) by linarith) hpos]
  have h5 := lowU_mul_le hx hz hz ℓ
  simp only [add_zero] at h5
  have h6 : ∑ t ∈ range ℓ, x t ≤ 21 / 10000 := by
    nlinarith [mul_le_mul_of_nonneg_right
      (show 998 / 1000 ≤ lowU x (fun _ ↦ 0) (fun _ ↦ 0) ℓ by linarith)
      (show 0 ≤ 1 + ∑ t ∈ range ℓ, x t by linarith)]
  rw [hX] at h1
  linarith

/-- Inequality (5) for one player, multiplied by `S ^ 2`. Here `x`, `a` and `b`
are the rates of the player and of its next and previous players, and `S` is
the total rate sum over a period. -/
lemma low_case5 {x : ℕ → ℝ} (hx : lowUnit x) (ha : lowUnit a) (hb : lowUnit b)
    (he : lowUnit e) {ℓ : ℕ} (hℓ : 0 < ℓ) {d y sx sa sb se S : ℝ} (hd : 0 < d)
    (hsx : sx = ∑ t ∈ range ℓ, x t) (hsa : sa = ∑ t ∈ range ℓ, a t)
    (hsb : sb = ∑ t ∈ range ℓ, b t) (hse : se = ∑ t ∈ range ℓ, e t)
    (hS : S = sx + sa + sb + se)
    (H4 : ∀ t < ℓ, lowU a b e t * (a t - b t) ≤ d * (y + 1 / 100 + 1 - lowU a b e t))
    (HW : ∑ t ∈ range ℓ, lowU a b e t * lowA a b e t ≤ (1 - lowU a b e ℓ) * (y + 1 / 100)) :
    max (2 * sb - sa + se) 0 * (S + sx) ≤ (y + 1 / 100 + 2 * S) * S ^ 2 := by
  have hsx0 : 0 ≤ sx := hsx ▸ sum_nonneg fun t _ ↦ (hx t).1
  have hsa0 : 0 ≤ sa := hsa ▸ sum_nonneg fun t _ ↦ (ha t).1
  have hsb0 : 0 ≤ sb := hsb ▸ sum_nonneg fun t _ ↦ (hb t).1
  have hse0 : 0 ≤ se := hse ▸ sum_nonneg fun t _ ↦ (he t).1
  have hU0 := lowU_nonneg ha hb he
  have hU1 := lowU_le_one ha hb he
  have hW1 : ∀ t ≤ ℓ, 1 - lowU a b e t ≤ sa + sb + se := by
    intro t ht
    have h := one_sub_le_lowU ha hb he t
    have hm := low_sum_mono (c := fun s ↦ a s + b s + e s)
      (fun s ↦ by have := ha s; have := hb s; have := he s; linarith) ht
    simp only [sum_add_distrib] at hm h
    rw [hsa, hsb, hse]; linarith
  rcases le_or_gt (2 * sb - sa + se) 0 with hγ | hγ
  · rw [max_eq_right hγ, zero_mul]
    have hex : ∃ t < ℓ, b t ≤ a t := by
      by_contra hne
      push Not at hne
      have : ∑ t ∈ range ℓ, a t < ∑ t ∈ range ℓ, b t :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.2 hℓ.ne') fun t ht ↦ hne t (mem_range.1 ht)
      rw [← hsa, ← hsb] at this
      linarith
    obtain ⟨t, ht, hab⟩ := hex
    have h4 := H4 t ht
    have h0 : 0 ≤ lowU a b e t * (a t - b t) := mul_nonneg (hU0 t) (by linarith)
    have hUt := hW1 t ht.le
    have hy : 0 ≤ y + 1 / 100 + 1 - lowU a b e t := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have : 0 ≤ y + 1 / 100 + 2 * S := by linarith
    positivity
  · rw [max_eq_left hγ.le]
    have hterm : ∀ t ∈ range ℓ, -a t + 2 * lowU a b e ℓ * b t + lowU a b e ℓ * e t ≤
        lowU a b e t * lowA a b e t := by
      intro t ht
      have ht' := mem_range.1 ht
      obtain ⟨a0, a1⟩ := ha t; obtain ⟨b0, b1⟩ := hb t; obtain ⟨e0, e1⟩ := he t
      have hUl : lowU a b e ℓ ≤ lowU a b e t := lowU_anti ha hb he ht'.le
      have hUl' : lowU a b e ℓ ≤ lowU a b e (t + 1) := lowU_anti ha hb he ht'
      have k1 : lowU a b e (t + 1) ≤ lowU a b e t * ((1 - a t) * (1 - b t)) := by
        rw [lowU_succ]
        refine mul_le_mul_of_nonneg_left ?_ (hU0 t)
        have : 0 ≤ (1 - a t) * (1 - b t) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have k2 : lowU a b e ℓ * e t ≤ lowU a b e t * ((1 - a t) * (1 - b t)) * e t :=
        mul_le_mul_of_nonneg_right (hUl'.trans k1) e0
      have k3 : lowU a b e ℓ * b t ≤ lowU a b e t * b t := mul_le_mul_of_nonneg_right hUl b0
      have k4 : lowU a b e t * a t ≤ a t := mul_le_of_le_one_left a0 (hU1 t)
      have hid : lowU a b e t * lowA a b e t = -(lowU a b e t * a t) +
          2 * (lowU a b e t * b t) + lowU a b e t * ((1 - a t) * (1 - b t)) * e t := by
        unfold lowA; ring
      linarith
    have hsum : -sa + 2 * lowU a b e ℓ * sb + lowU a b e ℓ * se ≤
        ∑ t ∈ range ℓ, lowU a b e t * lowA a b e t := by
      rw [hsa, hsb, hse, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      exact sum_le_sum hterm
    have hh0 : 0 ≤ 1 - lowU a b e ℓ := by linarith [hU1 ℓ]
    have hW := hW1 ℓ le_rfl
    have hkey : 2 * sb - sa + se ≤ (1 - lowU a b e ℓ) * (y + 1 / 100 + 2 * S) := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * sb + se ≤ 2 * S by linarith) hh0]
    have hY : 0 < y + 1 / 100 + 2 * S := by
      by_contra hY
      push Not at hY
      nlinarith [mul_nonneg hh0 (neg_nonneg.2 hY)]
    have h2 : 2 * sb - sa + se ≤ (S - sx) * (y + 1 / 100 + 2 * S) :=
      hkey.trans (mul_le_mul_of_nonneg_right (by linarith) hY.le)
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ S + sx by linarith),
      mul_nonneg (sq_nonneg sx) hY.le]

end Seq

/-! ### The final count -/

/-- The algebra at the end of Section 5 when `p0` is the smallest original
share. -/
lemma low_alg_min {p0 p1 p2 q G0 G1 G2 : ℝ} (hp0 : 0 ≤ p0) (hq : 0 ≤ q) (hm1 : p0 ≤ p1)
    (hm2 : p0 ≤ p2) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2)
    (h0 : 2 * p2 - p1 + q ≤ G0) (h1 : 2 * p0 - p2 + q ≤ G1) (h2 : 2 * p1 - p0 + q ≤ G2) :
    8 / 7 * (p0 + p1 + p2 + q) ^ 2 ≤ G0 * (p0 + p1 + p2 + q + p0) +
      G1 * (p0 + p1 + p2 + q + p1) + G2 * (p0 + p1 + p2 + q + p2) := by
  have hD0 : 0 ≤ (G0 - (2 * p2 - p1 + q)) + (G1 - (2 * p0 - p2 + q)) +
      (G2 - (2 * p1 - p0 + q)) := by linarith
  set D := (G0 - (2 * p2 - p1 + q)) + (G1 - (2 * p0 - p2 + q)) + (G2 - (2 * p1 - p0 + q))
    with hD
  have hb2 : p2 ≤ 2 * p0 + q + D := by linarith
  have hb1 : p1 ≤ 2 * p2 + q + D := by linarith
  have hsumG : G0 + G1 + G2 = (p0 + p1 + p2 + q) + 2 * q + D := by rw [hD]; ring
  set s := p0 + p1 + p2 + q with hs
  have hs0 : 0 ≤ s := by linarith
  have hs7 : s ≤ 7 * (p0 + 2 * q + D) := by linarith
  calc 8 / 7 * s ^ 2 = s ^ 2 + s * (s / 7) := by ring
    _ ≤ s ^ 2 + s * (p0 + 2 * q + D) := by nlinarith
    _ ≤ (s + p0) * (s + 2 * q + D) := by nlinarith [mul_nonneg hp0 hq, mul_nonneg hp0 hD0]
    _ = (s + p0) * (G0 + G1 + G2) := by rw [hsumG]
    _ ≤ _ := by nlinarith [mul_nonneg hG1 (sub_nonneg.2 hm1), mul_nonneg hG2 (sub_nonneg.2 hm2)]

/-- The algebra at the end of Section 5: the weighted positive parts of the
`g_i` add up to at least `8/7`, here multiplied by `s ^ 2`. -/
lemma low_alg {p0 p1 p2 q G0 G1 G2 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hq : 0 ≤ q) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hG2 : 0 ≤ G2)
    (h0 : 2 * p2 - p1 + q ≤ G0) (h1 : 2 * p0 - p2 + q ≤ G1) (h2 : 2 * p1 - p0 + q ≤ G2) :
    8 / 7 * (p0 + p1 + p2 + q) ^ 2 ≤ G0 * (p0 + p1 + p2 + q + p0) +
      G1 * (p0 + p1 + p2 + q + p1) + G2 * (p0 + p1 + p2 + q + p2) := by
  by_cases hA : p0 ≤ p1 ∧ p0 ≤ p2
  · exact low_alg_min hp0 hq hA.1 hA.2 hG0 hG1 hG2 h0 h1 h2
  · by_cases hB : p1 ≤ p0 ∧ p1 ≤ p2
    · have := low_alg_min hp1 hq hB.2 hB.1 hG1 hG2 hG0 h1 h2 h0
      nlinarith [this]
    · have hC : p2 ≤ p0 ∧ p2 ≤ p1 := by
        constructor
        · by_contra h; push Not at h hA hB
          rcases le_total p0 p1 with h' | h'
          · linarith [hA h']
          · linarith [hB h']
        · by_contra h; push Not at h hA hB
          rcases le_total p0 p1 with h' | h'
          · linarith [hA h']
          · linarith [hB h']
      have := low_alg_min hp2 hq hC.1 hC.2 hG2 hG0 hG1 h2 h0 h1
      nlinarith [this]

/-- The contradiction of Section 5 for sequences: no periodic data satisfy all
deviation inequalities when `d * ℓ ≤ 10⁻⁴`. Player `i` of the cyclic game has
next player `i + 1` and previous player `i - 1` in `Fin 3`; `u` are the rates
of the original players and `e` the rate of a stop by the additional players.
-/
theorem low_core {ℓ : ℕ} (hℓ : 0 < ℓ) {d : ℝ} (hd : 0 < d) (hdl : d * ℓ ≤ 1 / 10000)
    (u : Fin 3 → ℕ → ℝ) (e : ℕ → ℝ) (hu : ∀ k, lowUnit (u k)) (he : lowUnit e)
    (y : Fin 3 → ℝ) (H1 : y 0 + y 1 + y 2 ≤ 1002 / 1000) (H2 : ∀ i, -1 - 1 / 100 ≤ y i)
    (H4 : ∀ i, ∀ t < ℓ, lowU (u (i + 1)) (u (i - 1)) e t * (u (i + 1) t - u (i - 1) t) ≤
      d * (y i + 1 / 100 + 1 - lowU (u (i + 1)) (u (i - 1)) e t))
    (HW : ∀ i, ∑ t ∈ range ℓ, lowU (u (i + 1)) (u (i - 1)) e t *
        lowA (u (i + 1)) (u (i - 1)) e t ≤
      (1 - lowU (u (i + 1)) (u (i - 1)) e ℓ) * (y i + 1 / 100))
    (H0 : (∀ k, ∀ t < ℓ, u k t = 0) → (∀ t < ℓ, e t = 0) → y 0 = -1) : False := by
  obtain ⟨sk, hsk_def⟩ : ∃ f : Fin 3 → ℝ, ∀ k, f k = ∑ t ∈ range ℓ, u k t :=
    ⟨fun k ↦ ∑ t ∈ range ℓ, u k t, fun _ ↦ rfl⟩
  obtain ⟨s0, hs0_def⟩ : ∃ c : ℝ, c = ∑ t ∈ range ℓ, e t := ⟨_, rfl⟩
  have hsk : ∀ k, 0 ≤ sk k := fun k ↦ (hsk_def k) ▸ sum_nonneg fun t _ ↦ (hu k t).1
  have hs0 : 0 ≤ s0 := hs0_def ▸ sum_nonneg fun t _ ↦ (he t).1
  obtain ⟨s, hs_def⟩ : ∃ c : ℝ, c = sk 0 + sk 1 + sk 2 + s0 := ⟨_, rfl⟩
  have hsrot : ∀ i : Fin 3, s = sk i + sk (i + 1) + sk (i - 1) + s0 := by
    intro i; rw [hs_def]; fin_cases i
    · rfl
    · show _ = sk 1 + sk 2 + sk 0 + s0; ring
    · show _ = sk 2 + sk 0 + sk 1 + s0; ring
  -- Step 1: a player with low payoff
  obtain ⟨i0, hi0⟩ : ∃ i, y i ≤ 334 / 1000 := by
    by_contra h
    push Not at h
    linarith [h 0, h 1, h 2]
  have hh := low_step1 (hu _) (hu _) he hd hi0 (H4 i0) (HW i0)
  -- Step 2: all rate sums are small
  have hyj : y (i0 - 1) ≤ 3022 / 1000 := by
    have := H2 0; have := H2 1; have := H2 2
    fin_cases i0
    · show y 2 ≤ _; linarith
    · show y 0 ≤ _; linarith
    · show y 1 ≤ _; linarith
  have H4j := H4 (i0 - 1)
  have hrot : i0 - 1 - 1 = i0 + 1 := by fin_cases i0 <;> rfl
  simp only [sub_add_cancel, hrot] at H4j
  have hs4 := low_step2 (hu i0) (hu (i0 + 1)) (hu (i0 - 1)) he hd hdl hh hyj H4j
  rw [← hsk_def, ← hsk_def, ← hsk_def, ← hs0_def] at hs4
  have hslt : s < 4 / 1000 := by rw [hsrot i0]; linarith
  -- the rates do not all vanish
  have hspos : 0 < s := by
    by_contra hneg
    push Not at hneg
    have hz : ∀ k, sk k = 0 := fun k ↦ by
      have := hsrot k; linarith [hsk k, hsk (k + 1), hsk (k - 1)]
    have hz0 : s0 = 0 := by linarith [hsk 0, hsk 1, hsk 2]
    have hu0 : ∀ k, ∀ t < ℓ, u k t = 0 := fun k t ht ↦
      (sum_eq_zero_iff_of_nonneg fun t _ ↦ (hu k t).1).1 ((hsk_def k).symm.trans (hz k)) t
        (mem_range.2 ht)
    have he0 : ∀ t < ℓ, e t = 0 := fun t ht ↦
      (sum_eq_zero_iff_of_nonneg fun t _ ↦ (he t).1).1 (hs0_def.symm.trans hz0) t
        (mem_range.2 ht)
    have hy0 := H0 hu0 he0
    have h := H4 0 0 hℓ
    rw [lowU_zero, hu0 _ 0 hℓ, hu0 _ 0 hℓ, hy0] at h
    nlinarith
  -- Step 3: inequality (5) for every player
  have hc : ∀ i : Fin 3, max (2 * sk (i - 1) - sk (i + 1) + s0) 0 * (s + sk i) ≤
      (y i + 1 / 100 + 2 * s) * s ^ 2 := fun i ↦
    low_case5 (hu i) (hu (i + 1)) (hu (i - 1)) he hℓ hd (hsk_def i) (hsk_def (i + 1))
      (hsk_def (i - 1)) hs0_def (hsrot i) (H4 i) (HW i)
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  simp only [show (0 : Fin 3) - 1 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) - 1 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) - 1 = 1 from rfl, show (2 : Fin 3) + 1 = 0 from rfl] at c0 c1 c2
  -- Step 4: the count
  have halg := low_alg (hsk 0) (hsk 1) (hsk 2) hs0 (le_max_right _ 0) (le_max_right _ 0)
    (le_max_right _ 0) (le_max_left (2 * sk 2 - sk 1 + s0) 0)
    (le_max_left (2 * sk 0 - sk 2 + s0) 0) (le_max_left (2 * sk 1 - sk 0 + s0) 0)
  rw [← hs_def] at halg
  have hsum : 8 / 7 * s ^ 2 ≤ (y 0 + y 1 + y 2 + 3 / 100 + 6 * s) * s ^ 2 := by
    nlinarith [c0, c1, c2, halg]
  have hs2 : 0 < s ^ 2 := by positivity
  have := le_of_mul_le_mul_right hsum hs2
  linarith


/-! ### Expectations over the first quitting coalition -/

section Expect

open Function Sublevel.Concrete

variable {n : ℕ}

/-- Expected value of `f` over the nonempty coalitions that quit at one date
with rates `p`. -/
def lowStop (p : E n) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob p S * f S

/-- Expected value of `f` at the first quitting coalition, with `f ∅` if nobody
ever quits. -/
noncomputable def lowE (σ : Fin n → ℕ → ℝ) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑' t, survTo σ t * lowStop (rates σ t) f + survInf σ * f ∅

/-- The table in which every player receives `f`. -/
def lowTab (f : Finset (Fin n) → ℝ) : Finset (Fin n) → E n := fun S _ ↦ f S

/-- The profile `σ` from date `T` on. -/
def lowShift (T : ℕ) (σ : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ := fun k s ↦ σ k (s + T)

variable {σ : Fin n → ℕ → ℝ}

lemma payoff_eq_lowE (r : Finset (Fin n) → E n) (hσ : Valid σ) (i : Fin n) :
    payoff r σ i = lowE σ (fun S ↦ r S i) := by
  rw [payoff_apply r hσ]; rfl

lemma lowE_eq_payoff (hσ : Valid σ) (f : Finset (Fin n) → ℝ) (i : Fin n) :
    lowE σ f = payoff (lowTab f) σ i := by
  rw [payoff_eq_lowE _ hσ]; rfl

lemma lowE_mono [NeZero n] (hσ : Valid σ) {f g : Finset (Fin n) → ℝ} (h : ∀ S, f S ≤ g S) :
    lowE σ f ≤ lowE σ g := by
  rw [lowE_eq_payoff hσ f 0, lowE_eq_payoff hσ g 0]
  exact payoff_mono _ hσ h

lemma lowE_const [NeZero n] (hσ : Valid σ) (c : ℝ) : lowE σ (fun _ ↦ c) = c := by
  rw [lowE_eq_payoff hσ _ 0]
  exact payoff_const _ hσ fun _ ↦ rfl

lemma lowE_mul [NeZero n] (hσ : Valid σ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    lowE σ (fun S ↦ c * f S) = c * lowE σ f := by
  rw [lowE_eq_payoff hσ _ 0, lowE_eq_payoff hσ f 0]
  rw [payoff_affine _ hσ (r' := lowTab f) (M := c) (k := 0) fun S ↦ by simp [lowTab]]
  ring

lemma lowE_add [NeZero n] (hσ : Valid σ) (f g : Finset (Fin n) → ℝ) :
    lowE σ (fun S ↦ f S + g S) = lowE σ f + lowE σ g := by
  have hf : Summable fun t ↦ survTo σ t * lowStop (rates σ t) f :=
    summable_term (lowTab f) hσ 0
  have hg : Summable fun t ↦ survTo σ t * lowStop (rates σ t) g :=
    summable_term (lowTab g) hσ 0
  have hs : ∀ p : E n, lowStop p (fun S ↦ f S + g S) = lowStop p f + lowStop p g := by
    intro p; simp only [lowStop, mul_add, sum_add_distrib]
  simp only [lowE, hs, mul_add]
  rw [Summable.tsum_add hf hg]
  ring

lemma lowE_sum [NeZero n] (hσ : Valid σ) {ι : Type*} (s : Finset ι)
    (F : ι → Finset (Fin n) → ℝ) :
    lowE σ (fun S ↦ ∑ j ∈ s, F j S) = ∑ j ∈ s, lowE σ (F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowE_const hσ 0
  | insert j s hj ih =>
    simp only [sum_insert hj]
    rw [lowE_add hσ (F j) (fun S ↦ ∑ j ∈ s, F j S), ih]

lemma lowE_cons [NeZero n] (hσ : Valid σ) (f : Finset (Fin n) → ℝ) :
    lowE σ f = lowStop (rates σ 0) f + prob (rates σ 0) ∅ * lowE (drop1 σ) f := by
  rw [lowE_eq_payoff hσ f 0, payoff_eq_out _ hσ, out_eq_stop,
    lowE_eq_payoff (valid_drop1 hσ) f 0]
  rfl

lemma valid_lowShift (hσ : Valid σ) (T : ℕ) : Valid (lowShift T σ) := fun k s ↦ hσ k (s + T)

/-- The first `T` dates of the expectation and the remainder from date `T`. -/
lemma lowE_shift [NeZero n] (hσ : Valid σ) (f : Finset (Fin n) → ℝ) (T : ℕ) :
    lowE σ f = ∑ t ∈ range T, survTo σ t * lowStop (rates σ t) f +
      survTo σ T * lowE (lowShift T σ) f := by
  induction T with
  | zero =>
    have : lowShift 0 σ = σ := by funext k s; simp [lowShift]
    simp [this, survTo_zero]
  | succ T ih =>
    have h1 := lowE_cons (valid_lowShift hσ T) f
    have hr : rates (lowShift T σ) 0 = rates σ T := by funext k; simp [lowShift, rates]
    have hd : drop1 (lowShift T σ) = lowShift (T + 1) σ := by
      funext k s; simp only [drop1, lowShift]; congr 1; omega
    rw [hr, hd] at h1
    rw [ih, h1, sum_range_succ, survTo_succ]
    ring

/-- A player whose rates vanish never belongs to the quitting coalition. -/
lemma low_prob_eq_zero {p : E n} {k : Fin n} (hk : p k = 0) {S : Finset (Fin n)} (hS : k ∈ S) :
    prob p S = 0 :=
  mul_eq_zero_of_left (prod_eq_zero hS hk) _

lemma low_prob_empty_eq_zero {p : E n} {k : Fin n} (hk : p k = 1) : prob p ∅ = 0 :=
  mul_eq_zero_of_right _ (prod_eq_zero (i := k) (by simp) (by simp [hk]))

lemma lowE_congr_zero (σ : Fin n → ℕ → ℝ) {k : Fin n} (hk : ∀ t, σ k t = 0)
    {f g : Finset (Fin n) → ℝ} (h : ∀ S, k ∉ S → f S = g S) : lowE σ f = lowE σ g := by
  have hs : ∀ t, lowStop (rates σ t) f = lowStop (rates σ t) g := by
    intro t
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS : k ∈ S
    · rw [low_prob_eq_zero (hk t) hS, zero_mul, zero_mul]
    · rw [h S hS]
  simp only [lowE, hs, h ∅ (notMem_empty k)]

/-! ### Expectations of products of indicators -/

lemma low_sum_prob_ite (p : E n) (α β : Fin n → ℝ) :
    ∑ S, prob p S * ∏ k, (if k ∈ S then α k else β k) =
      ∏ k, (p k * α k + (1 - p k) * β k) := by
  rw [Finset.prod_add (fun k ↦ p k * α k) (fun k ↦ (1 - p k) * β k) univ, powerset_univ]
  refine sum_congr rfl fun S _ ↦ ?_
  have h1 : ∏ k, (if k ∈ S then α k else β k) = (∏ k ∈ S, α k) * ∏ k ∈ Sᶜ, β k := by
    rw [prod_ite]
    congr 1
    · congr 1; ext k; simp
    · congr 1; ext k; simp
  rw [h1, prob, prod_mul_distrib, prod_mul_distrib, compl_eq_univ_sdiff]
  ring

/-- The probability that all players of `K` quit is the product of their rates. -/
lemma low_sum_prob_sub (p : E n) (K : Finset (Fin n)) :
    ∑ S, prob p S * (if K ⊆ S then 1 else 0) = ∏ k ∈ K, p k := by
  have h : ∀ S : Finset (Fin n), (if K ⊆ S then (1 : ℝ) else 0) =
      ∏ k, (if k ∈ S then 1 else (if k ∈ K then 0 else 1)) := by
    intro S
    by_cases hKS : K ⊆ S
    · rw [if_pos hKS]
      symm
      refine prod_eq_one fun k _ ↦ ?_
      by_cases hk : k ∈ S
      · simp [hk]
      · have : k ∉ K := fun h ↦ hk (hKS h)
        simp [hk, this]
    · rw [if_neg hKS]
      obtain ⟨k, hkK, hkS⟩ := not_subset.1 hKS
      symm
      exact prod_eq_zero (mem_univ k) (by simp [hkK, hkS])
  simp_rw [h]
  rw [low_sum_prob_ite]
  trans ∏ k, (if k ∈ K then p k else 1)
  · refine prod_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ K <;> simp [hk]
  · rw [prod_ite_mem, univ_inter]

end Expect

end Sublevel.Sem
