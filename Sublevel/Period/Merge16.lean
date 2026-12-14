import Sublevel.Period.Merge

/-!
# Merging dates at a cost independent of the number of players

Section 4.3 of `paper/n_player_periodic_equilibria.tex`, "A bound
independent of the number of players". The theorem `merge16` has the shape of
`merge` with the bound `8 * W / k` in place of `2 * n * W / k`.

Every planned date is written as the minimum of two independent samples
whose survival functions are the square roots of the original one. The
blocks are chosen for the masses of the two smallest entries of one sample.
A new tie in the first occupied block forces, up to a swap of one player's two
samples, both samples to start in that block, which costs a square of a small
probability instead of a sum over pairs of players.
-/

namespace Sublevel.Dates

open Finset

variable {n N c : ℕ}

/-! ### Generic sums over profiles -/

/-- The image of a product law under a coordinatewise map, for real-valued
statistics. -/
lemma sum_map16 {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : Fin n → α → ℝ) (g : α → β) (F : (Fin n → β) → ℝ) :
    ∑ z : Fin n → α, (∏ j, μ j (z j)) * F (g ∘ z) =
      ∑ e : Fin n → β, (∏ j, ∑ a ∈ univ.filter (fun a ↦ g a = e j), μ j a) * F e := by
  rw [← sum_fiberwise univ (fun z : Fin n → α ↦ g ∘ z)]
  refine sum_congr rfl fun e _ ↦ ?_
  have hF : ∀ z ∈ univ.filter (fun z : Fin n → α ↦ g ∘ z = e),
      (∏ j, μ j (z j)) * F (g ∘ z) = (∏ j, μ j (z j)) * F e := by
    intro z hz
    rw [(mem_filter.1 hz).2]
  rw [sum_congr rfl hF, ← sum_mul]
  congr 1
  rw [prod_univ_sum]
  congr 1
  ext z
  simp [Fintype.mem_piFinset, funext_iff]

/-- Two independent samples: a statistic of the first sample times a statistic
of the second one has the product expectation. -/
lemma sum_pair16 {α : Type*} [Fintype α] (μ ν : Fin n → α → ℝ) (f g : (Fin n → α) → ℝ) :
    ∑ w : Fin n → α × α, (∏ j, μ j (w j).1 * ν j (w j).2) *
        (f (fun j ↦ (w j).1) * g (fun j ↦ (w j).2)) =
      (∑ u : Fin n → α, (∏ j, μ j (u j)) * f u) * ∑ v : Fin n → α, (∏ j, ν j (v j)) * g v := by
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun w ↦ ?_
  simp only [Equiv.arrowProdEquivProdArrow_apply, prod_mul_distrib]
  ring

/-! ### Square roots of survival functions -/

/-- The mass of `L j` on the dates from `t` on, for a natural number `t`. -/
def tail16 (L : Laws n N) (j : Fin n) (t : ℕ) : ℝ :=
  ∑ y ∈ univ.filter (fun y : Fin (N + 1) ↦ t ≤ (y : ℕ)), L j y

/-- The law whose survival function is the square root of the survival
function of `L j`. The minimum of two independent draws from it has law
`L j`. -/
noncomputable def half16 (L : Laws n N) : Laws n N :=
  fun j x ↦ Real.sqrt (tail16 L j x) - Real.sqrt (tail16 L j ((x : ℕ) + 1))

lemma ite_split16 (x m : Fin (N + 1)) (f : ℝ) :
    (if (x : ℕ) ≤ m then f else 0) =
      (if m = x then f else 0) + if (x : ℕ) + 1 ≤ m then f else 0 := by
  by_cases h : m = x
  · subst h
    simp
  · have h' : (m : ℕ) ≠ x := fun e ↦ h (Fin.ext e)
    rw [if_neg h, zero_add]
    exact if_congr ⟨fun e ↦ by omega, fun e ↦ by omega⟩ rfl rfl

lemma tail16_succ (L : Laws n N) (j : Fin n) (x : Fin (N + 1)) :
    tail16 L j x = L j x + tail16 L j ((x : ℕ) + 1) := by
  simp only [tail16, sum_filter]
  rw [sum_congr rfl fun m _ ↦ ite_split16 x m (L j m), sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]

lemma tail16_nonneg {L : Laws n N} (hL : IsLaws L) (j : Fin n) (t : ℕ) : 0 ≤ tail16 L j t :=
  sum_nonneg fun y _ ↦ (hL j).1 y

lemma tail16_zero {L : Laws n N} (hL : IsLaws L) (j : Fin n) : tail16 L j 0 = 1 := by
  simp [tail16, (hL j).2]

lemma tail16_last (L : Laws n N) (j : Fin n) : tail16 L j (N + 1) = 0 := by
  unfold tail16
  refine sum_eq_zero fun y hy ↦ ?_
  have h1 := (mem_filter.1 hy).2
  have h2 := y.isLt
  omega

lemma half16_nonneg {L : Laws n N} (hL : IsLaws L) (j : Fin n) (x : Fin (N + 1)) :
    0 ≤ half16 L j x := by
  refine sub_nonneg.2 (Real.sqrt_le_sqrt ?_)
  rw [tail16_succ L j x]
  linarith [(hL j).1 x]

lemma tele16 (f : ℕ → ℝ) (t : ℕ) : ∀ m, ∑ a ∈ range m, (if t ≤ a then f a - f (a + 1) else 0) =
    if t ≤ m then f t - f m else 0 := by
  intro m
  induction m with
  | zero =>
    simp only [range_zero, sum_empty]
    split_ifs with h
    · obtain rfl : t = 0 := by omega
      ring
    · rfl
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h1 : t ≤ m
    · rw [if_pos h1, if_pos h1, if_pos (by omega)]
      ring
    · by_cases h2 : t ≤ m + 1
      · obtain rfl : t = m + 1 := by omega
        simp
      · rw [if_neg h1, if_neg h1, if_neg h2, add_zero]

lemma sum_half16_tail (L : Laws n N) (j : Fin n) {t : ℕ} (ht : t ≤ N + 1) :
    ∑ a : Fin (N + 1), (if t ≤ (a : ℕ) then half16 L j a else 0) = Real.sqrt (tail16 L j t) := by
  have h := tele16 (fun s ↦ Real.sqrt (tail16 L j s)) t (N + 1)
  rw [if_pos ht, tail16_last, Real.sqrt_zero, sub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun s ↦ if t ≤ s then
    Real.sqrt (tail16 L j s) - Real.sqrt (tail16 L j (s + 1)) else 0) (N + 1)).trans h

lemma sum_half16 {L : Laws n N} (hL : IsLaws L) (j : Fin n) : ∑ a, half16 L j a = 1 := by
  have h := sum_half16_tail L j (t := 0) (Nat.zero_le _)
  simp only [zero_le, if_true, tail16_zero hL, Real.sqrt_one] at h
  exact h

lemma isLaws_half16 {L : Laws n N} (hL : IsLaws L) : IsLaws (half16 L) :=
  fun j ↦ ⟨half16_nonneg hL j, sum_half16 hL j⟩

lemma sum_pair_tail16 {L : Laws n N} (hL : IsLaws L) (j : Fin n) {t : ℕ} (ht : t ≤ N + 1) :
    ∑ p : Fin (N + 1) × Fin (N + 1), (if t ≤ ((min p.1 p.2 : Fin (N + 1)) : ℕ) then
      half16 L j p.1 * half16 L j p.2 else 0) = tail16 L j t := by
  have key : ∀ a b : Fin (N + 1), (if t ≤ ((min a b : Fin (N + 1)) : ℕ) then
      half16 L j a * half16 L j b else 0) =
      (if t ≤ (a : ℕ) then half16 L j a else 0) * (if t ≤ (b : ℕ) then half16 L j b else 0) := by
    intro a b
    rw [Fin.coe_min]
    by_cases h1 : t ≤ (a : ℕ) <;> by_cases h2 : t ≤ (b : ℕ)
    · rw [if_pos (le_min h1 h2), if_pos h1, if_pos h2]
    · rw [if_neg (fun h ↦ h2 (h.trans (min_le_right _ _))), if_neg h2, mul_zero]
    · rw [if_neg (fun h ↦ h1 (h.trans (min_le_left _ _))), if_neg h1, zero_mul]
    · rw [if_neg (fun h ↦ h1 (h.trans (min_le_left _ _))), if_neg h1, zero_mul]
  simp only [Fintype.sum_prod_type, key]
  rw [← Fintype.sum_mul_sum, sum_half16_tail L j ht, Real.mul_self_sqrt (tail16_nonneg hL j t)]

/-- The minimum of two independent draws from `half16 L j` has law `L j`. -/
lemma minlaw16 {L : Laws n N} (hL : IsLaws L) (j : Fin n) (y : Fin (N + 1)) :
    ∑ p ∈ univ.filter (fun p : Fin (N + 1) × Fin (N + 1) ↦ min p.1 p.2 = y),
      half16 L j p.1 * half16 L j p.2 = L j y := by
  rw [sum_filter]
  have hy := y.isLt
  have h1 := sum_pair_tail16 hL j (t := y) (by omega)
  have h2 := sum_pair_tail16 hL j (t := (y : ℕ) + 1) (by omega)
  rw [tail16_succ] at h1
  rw [sum_congr rfl fun p _ ↦ ite_split16 y (min p.1 p.2) (half16 L j p.1 * half16 L j p.2),
    sum_add_distrib, h2] at h1
  linarith

/-- The weight of a pair of samples under the halved laws. -/
noncomputable def pw16 (L : Laws n N) (w : Fin n → Fin (N + 1) × Fin (N + 1)) : ℝ :=
  ∏ j, half16 L j (w j).1 * half16 L j (w j).2

/-- The planned dates of a pair of samples: the coordinatewise minima. -/
def tau16 (w : Fin n → Fin (N + 1) × Fin (N + 1)) : Fin n → Fin (N + 1) :=
  fun j ↦ min (w j).1 (w j).2

/-- Expectations under `L` are expectations of the minima of two independent
samples from `half16 L`. -/
lemma sum_two16 {L : Laws n N} (hL : IsLaws L) (F : (Fin n → Fin (N + 1)) → ℝ) :
    ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) * F d = ∑ w, pw16 L w * F (tau16 w) := by
  have h := sum_map16 (fun j (p : Fin (N + 1) × Fin (N + 1)) ↦ half16 L j p.1 * half16 L j p.2)
    (fun p ↦ min p.1 p.2) F
  simp only [minlaw16 hL] at h
  exact h.symm

/-! ### A swap of one player's two samples -/

/-- At least two players in `J` occupy block `B` under `u`, and no player in
`J` occupies an earlier block. -/
abbrev tie16 (J : Finset (Fin n)) (B : Fin (c + 1)) (u : Fin n → Fin (c + 1)) : Prop :=
  (∀ j ∈ J, B ≤ u j) ∧ ∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧ u j = B ∧ u k = B

/-- An injection argument: if an involution preserving the weights maps the
part of `P` outside `G` into `P ∩ G`, then `P` weighs at most twice `G`. -/
lemma inj_bound16 {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (hω : ∀ x, 0 ≤ ω x)
    (P G : ι → Prop) [DecidablePred P] [DecidablePred G] (σ : ι → ι)
    (hσ : Function.Involutive σ) (hωσ : ∀ x, ω (σ x) = ω x) (hPσ : ∀ x, P x → P (σ x))
    (hgood : ∀ x, P x → ¬ G x → G (σ x)) :
    ∑ x, ω x * (if P x then 1 else 0) ≤ 2 * ∑ x, ω x * (if G x then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter, ← sum_filter_add_sum_filter_not (univ.filter P) G]
  have h1 : ∑ x ∈ (univ.filter P).filter (fun x ↦ ¬ G x), ω x ≤
      ∑ x ∈ (univ.filter P).filter G, ω x := by
    calc _ = ∑ x ∈ (univ.filter P).filter (fun x ↦ ¬ G x), ω (σ x) :=
          sum_congr rfl fun x _ ↦ (hωσ x).symm
      _ = ∑ x ∈ ((univ.filter P).filter (fun x ↦ ¬ G x)).image σ, ω x :=
          (sum_image fun x _ y _ h ↦ hσ.injective h).symm
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ ↦ hω x
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          exact ⟨hPσ x hx.1, hgood x hx.1 hx.2⟩
  have h2 : ∑ x ∈ (univ.filter P).filter G, ω x ≤ ∑ x ∈ univ.filter G, ω x :=
    sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.2) fun x _ _ ↦ hω x
  linarith

/-- Swap the two samples of player `k`, or do nothing. -/
def swapAt16 (w : Fin n → Fin (N + 1) × Fin (N + 1)) :
    Option (Fin n) → Fin n → Fin (N + 1) × Fin (N + 1)
  | none => w
  | some k => Function.update w k (w k).swap

/-- The largest player in `J` whose planned block is `B`, if any. -/
def key16 (φ : Fin (N + 1) → Fin (c + 1)) (J : Finset (Fin n)) (B : Fin (c + 1))
    (t : Fin n → Fin (N + 1)) : Option (Fin n) :=
  if h : (J.filter fun j ↦ φ (t j) = B).Nonempty then
    some ((J.filter fun j ↦ φ (t j) = B).max' h) else none

/-- Swap the two samples of the largest player in `J` whose planned block is
`B`. The planned dates do not change, so this is an involution. -/
def swap16 (φ : Fin (N + 1) → Fin (c + 1)) (J : Finset (Fin n)) (B : Fin (c + 1))
    (w : Fin n → Fin (N + 1) × Fin (N + 1)) : Fin n → Fin (N + 1) × Fin (N + 1) :=
  swapAt16 w (key16 φ J B (tau16 w))

lemma tau16_swapAt16 (w : Fin n → Fin (N + 1) × Fin (N + 1)) (o : Option (Fin n)) :
    tau16 (swapAt16 w o) = tau16 w := by
  cases o with
  | none => rfl
  | some k =>
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [swapAt16, tau16, Function.update_self, Prod.fst_swap, Prod.snd_swap]
      exact min_comm _ _
    · simp only [swapAt16, tau16, Function.update_of_ne hj]

lemma swapAt16_invol (w : Fin n → Fin (N + 1) × Fin (N + 1)) (o : Option (Fin n)) :
    swapAt16 (swapAt16 w o) o = w := by
  cases o with
  | none => rfl
  | some k => simp [swapAt16]

lemma swap16_invol (φ : Fin (N + 1) → Fin (c + 1)) (J : Finset (Fin n)) (B : Fin (c + 1)) :
    Function.Involutive (swap16 φ J B) := fun w ↦ by
  unfold swap16
  rw [tau16_swapAt16, swapAt16_invol]

lemma tau16_swap16 (φ : Fin (N + 1) → Fin (c + 1)) (J : Finset (Fin n)) (B : Fin (c + 1))
    (w : Fin n → Fin (N + 1) × Fin (N + 1)) : tau16 (swap16 φ J B w) = tau16 w :=
  tau16_swapAt16 _ _

lemma pw16_swap16 (L : Laws n N) (φ : Fin (N + 1) → Fin (c + 1)) (J : Finset (Fin n))
    (B : Fin (c + 1)) (w : Fin n → Fin (N + 1) × Fin (N + 1)) :
    pw16 L (swap16 φ J B w) = pw16 L w := by
  unfold swap16
  cases key16 φ J B (tau16 w) with
  | none => rfl
  | some k =>
    unfold pw16
    refine prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj
      simp only [swapAt16, Function.update_self, Prod.fst_swap, Prod.snd_swap]
      ring
    · simp only [swapAt16, Function.update_of_ne hj]

lemma lower16 {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ) {B : Fin (c + 1)}
    {p : Fin (N + 1) × Fin (N + 1)} (h : B ≤ φ (min p.1 p.2)) : B ≤ φ p.1 ∧ B ≤ φ p.2 := by
  rw [hmono.map_min] at h
  exact le_min_iff.1 h

lemma hitmin16 {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ) {B : Fin (c + 1)}
    {p : Fin (N + 1) × Fin (N + 1)} (h : φ (min p.1 p.2) = B) : φ p.1 = B ∨ φ p.2 = B := by
  rw [hmono.map_min] at h
  rcases min_choice (φ p.1) (φ p.2) with h' | h'
  · exact Or.inl (h'.symm.trans h)
  · exact Or.inr (h'.symm.trans h)

lemma inf_eq16 {J : Finset (Fin n)} {u : Fin n → Fin (c + 1)} {B : Fin (c + 1)}
    (hJ : ∀ j ∈ J, B ≤ u j) {j : Fin n} (hj : j ∈ J) (hu : u j = B) : J.inf u = B :=
  le_antisymm ((Finset.inf_le hj).trans_eq hu) (Finset.le_inf hJ)

/-- On a tie outside the event that both samples start in block `B`, the swap
lands in that event. -/
lemma swap16_good {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ) {J : Finset (Fin n)}
    {B : Fin (c + 1)} {w : Fin n → Fin (N + 1) × Fin (N + 1)} (hP : tie16 J B (φ ∘ tau16 w))
    (hG : ¬ (J.inf (φ ∘ fun j ↦ (w j).1) = B ∧ J.inf (φ ∘ fun j ↦ (w j).2) = B)) :
    J.inf (φ ∘ fun j ↦ (swap16 φ J B w j).1) = B ∧
      J.inf (φ ∘ fun j ↦ (swap16 φ J B w j).2) = B := by
  obtain ⟨hlow, j, hj, k, hk, hjk, hjB, hkB⟩ := hP
  have hne : (J.filter fun j ↦ φ (tau16 w j) = B).Nonempty := ⟨j, mem_filter.2 ⟨hj, hjB⟩⟩
  have hsw : swap16 φ J B w = Function.update w ((J.filter fun j ↦ φ (tau16 w j) = B).max' hne)
      (w ((J.filter fun j ↦ φ (tau16 w j) = B).max' hne)).swap := by
    rw [swap16, key16, dif_pos hne]
    rfl
  have hcard : 1 < (J.filter fun j ↦ φ (tau16 w j) = B).card :=
    one_lt_card.2 ⟨j, mem_filter.2 ⟨hj, hjB⟩, k, mem_filter.2 ⟨hk, hkB⟩, hjk⟩
  have hlt := min'_lt_max'_of_card _ hcard
  have hj0 := mem_filter.1 (min'_mem _ hne)
  have hk0 := mem_filter.1 (max'_mem _ hne)
  generalize (J.filter fun j ↦ φ (tau16 w j) = B).max' hne = k0 at hsw hlt hk0
  generalize (J.filter fun j ↦ φ (tau16 w j) = B).min' _ = j0 at hlt hj0
  rw [hsw]
  have hlow' : ∀ i ∈ J, B ≤ φ (w i).1 ∧ B ≤ φ (w i).2 := fun i hi ↦
    lower16 hmono (p := w i) (hlow i hi)
  have hne0 : j0 ≠ k0 := ne_of_lt hlt
  have hl1 : ∀ i ∈ J, B ≤ (φ ∘ fun j ↦ (Function.update w k0 (w k0).swap j).1) i := by
    intro i hi
    by_cases h : i = k0
    · subst h
      simp [hlow' i hi]
    · simp [Function.update_of_ne h, hlow' i hi]
  have hl2 : ∀ i ∈ J, B ≤ (φ ∘ fun j ↦ (Function.update w k0 (w k0).swap j).2) i := by
    intro i hi
    by_cases h : i = k0
    · subst h
      simp [hlow' i hi]
    · simp [Function.update_of_ne h, hlow' i hi]
  have hj0' := hitmin16 hmono (p := w j0) hj0.2
  have hk0' := hitmin16 hmono (p := w k0) hk0.2
  by_cases hU : ∃ i ∈ J, φ (w i).1 = B
  · obtain ⟨i, hi, hiB⟩ := hU
    have hV : ∀ i ∈ J, φ (w i).2 ≠ B := fun i' hi' hiB' ↦
      hG ⟨inf_eq16 (fun j hj ↦ (hlow' j hj).1) hi hiB,
        inf_eq16 (fun j hj ↦ (hlow' j hj).2) hi' hiB'⟩
    have h1 : φ (w j0).1 = B := hj0'.resolve_right (hV j0 hj0.1)
    have h2 : φ (w k0).1 = B := hk0'.resolve_right (hV k0 hk0.1)
    refine ⟨inf_eq16 hl1 hj0.1 ?_, inf_eq16 hl2 hk0.1 ?_⟩
    · simp [Function.update_of_ne hne0, h1]
    · simp [h2]
  · push Not at hU
    have h1 : φ (w j0).2 = B := hj0'.resolve_left (hU j0 hj0.1)
    have h2 : φ (w k0).2 = B := hk0'.resolve_left (hU k0 hk0.1)
    refine ⟨inf_eq16 hl1 hk0.1 ?_, inf_eq16 hl2 hj0.1 ?_⟩
    · simp [h2]
    · simp [Function.update_of_ne hne0, h1]

/-- **Two players in the first block.** The probability that the first block
occupied by `J` is `B` and holds at least two players of `J` is at most twice
the square of the probability that one sample starts in `B`. -/
lemma tie16_le {L : Laws n N} (hL : IsLaws L) {φ : Fin (N + 1) → Fin (c + 1)}
    (hmono : Monotone φ) (J : Finset (Fin n)) (B : Fin (c + 1)) :
    ∑ w, pw16 L w * (if tie16 J B (φ ∘ tau16 w) then 1 else 0) ≤
      2 * (∑ u : Fin n → Fin (N + 1), (∏ j, half16 L j (u j)) *
        (if J.inf (φ ∘ u) = B then 1 else 0)) ^ 2 := by
  have hω : ∀ w, 0 ≤ pw16 L w := fun w ↦ prod_nonneg fun j _ ↦
    mul_nonneg (half16_nonneg hL j _) (half16_nonneg hL j _)
  have h := inj_bound16 (pw16 L) hω (fun w ↦ tie16 J B (φ ∘ tau16 w))
    (fun w ↦ J.inf (φ ∘ fun j ↦ (w j).1) = B ∧ J.inf (φ ∘ fun j ↦ (w j).2) = B)
    (swap16 φ J B) (swap16_invol φ J B) (pw16_swap16 L φ J B)
    (fun w hw ↦ by
      show tie16 J B (φ ∘ tau16 (swap16 φ J B w))
      rw [tau16_swap16]
      exact hw)
    (fun w hP hG ↦ swap16_good hmono hP hG)
  refine h.trans (le_of_eq ?_)
  congr 1
  have hp := sum_pair16 (half16 L) (half16 L) (fun u ↦ if J.inf (φ ∘ u) = B then (1 : ℝ) else 0)
    (fun u ↦ if J.inf (φ ∘ u) = B then (1 : ℝ) else 0)
  rw [sq, ← hp]
  refine sum_congr rfl fun w _ ↦ ?_
  unfold pw16
  congr 1
  split_ifs <;> simp_all

/-! ### Blocks of small mass

The greedy construction runs over the finite dates `0, …, N - 1`. A date joins
the current block as long as the block mass stays at most `ρ`. Otherwise it
opens a new block. Every block then has mass at most `ρ` or consists of one
date, and two adjacent blocks carry more than `ρ` together. -/

/-- The invariant of the greedy construction for blocks of mass at most `ρ`
on the first `N` dates. -/
structure IsBlocks16 (m : ℕ → ℝ) (ρ : ℝ) (N c : ℕ) (f rep : ℕ → ℕ) : Prop where
  pos : 0 < c
  lt : ∀ t < N, f t < c
  mono : ∀ s t, s ≤ t → t < N → f s ≤ f t
  rep_lt : ∀ B < c, rep B < N
  f_rep : ∀ B < c, f (rep B) = B
  small : ∀ B < c, bmass m f N B ≤ ρ ∨ ∀ s < N, ∀ t < N, f s = B → f t = B → s = t
  pair : ∀ B, B + 1 < c → ρ < bmass m f N B + bmass m f N (B + 1)

/-- The greedy step that adds date `N` to the last block. -/
lemma IsBlocks16.extend_same {m : ℕ → ℝ} {ρ : ℝ} {N c : ℕ} {f rep : ℕ → ℕ}
    (hb : IsBlocks16 m ρ N c f rep) (hm : ∀ t, 0 ≤ m t) (h : bmass m f N (c - 1) + m N ≤ ρ) :
    IsBlocks16 m ρ (N + 1) c (fun t ↦ if t < N then f t else c - 1) rep := by
  have hc := hb.pos
  have hbm : ∀ B, bmass m (fun t ↦ if t < N then f t else c - 1) (N + 1) B =
      bmass m f N B + (if c - 1 = B then m N else 0) := by
    intro B
    rw [bmass_succ m (fun t ht ↦ if_pos ht)]
    simp
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htN : t < N
    · simp only [if_pos htN]; exact hb.lt t htN
    · simp only [if_neg htN]; omega
  · intro s t hst ht
    by_cases htN : t < N
    · have hsN : s < N := lt_of_le_of_lt hst htN
      simp only [if_pos htN, if_pos hsN]
      exact hb.mono s t hst htN
    · simp only [if_neg htN]
      by_cases hsN : s < N
      · simp only [if_pos hsN]; have := hb.lt s hsN; omega
      · simp only [if_neg hsN]; exact le_rfl
  · intro B hB
    have := hb.rep_lt B hB
    omega
  · intro B hB
    simp only [if_pos (hb.rep_lt B hB)]
    exact hb.f_rep B hB
  · intro B hB
    rw [hbm]
    by_cases hB0 : c - 1 = B
    · left
      subst hB0
      simpa using h
    · rw [if_neg hB0, add_zero]
      rcases hb.small B hB with h1 | h1
      · exact Or.inl h1
      · right
        intro s hs t ht hfs hft
        have hs' : s < N := by
          by_contra hsN
          simp only [if_neg hsN] at hfs
          exact hB0 hfs
        have ht' : t < N := by
          by_contra htN
          simp only [if_neg htN] at hft
          exact hB0 hft
        simp only [if_pos hs'] at hfs
        simp only [if_pos ht'] at hft
        exact h1 s hs' t ht' hfs hft
  · intro B hB
    rw [hbm, hbm]
    have h1 := hb.pair B hB
    have h2 := hm N
    split_ifs <;> linarith

/-- The greedy step that opens a new block at date `N`. -/
lemma IsBlocks16.extend_new {m : ℕ → ℝ} {ρ : ℝ} {N c : ℕ} {f rep : ℕ → ℕ}
    (hb : IsBlocks16 m ρ N c f rep) (h : ρ < bmass m f N (c - 1) + m N) :
    IsBlocks16 m ρ (N + 1) (c + 1) (fun t ↦ if t < N then f t else c)
      (fun B ↦ if B = c then N else rep B) := by
  have hc := hb.pos
  have hbm : ∀ B, bmass m (fun t ↦ if t < N then f t else c) (N + 1) B =
      bmass m f N B + (if c = B then m N else 0) := by
    intro B
    rw [bmass_succ m (fun t ht ↦ if_pos ht)]
    simp
  have hzero : bmass m f N c = 0 :=
    sum_eq_zero fun t ht ↦ if_neg (ne_of_lt (hb.lt t (mem_range.1 ht)))
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htN : t < N
    · simp only [if_pos htN]; have := hb.lt t htN; omega
    · simp only [if_neg htN]; omega
  · intro s t hst ht
    by_cases htN : t < N
    · have hsN : s < N := lt_of_le_of_lt hst htN
      simp only [if_pos htN, if_pos hsN]
      exact hb.mono s t hst htN
    · simp only [if_neg htN]
      by_cases hsN : s < N
      · simp only [if_pos hsN]; have := hb.lt s hsN; omega
      · simp only [if_neg hsN]; exact le_rfl
  · intro B hB
    by_cases hBc : B = c
    · simp only [if_pos hBc]; omega
    · simp only [if_neg hBc]; have := hb.rep_lt B (by omega); omega
  · intro B hB
    by_cases hBc : B = c
    · simp only [if_pos hBc, lt_irrefl, if_false]; exact hBc.symm
    · have hB' : B < c := by omega
      simp only [if_neg hBc, if_pos (hb.rep_lt B hB')]
      exact hb.f_rep B hB'
  · intro B hB
    by_cases hBc : B = c
    · right
      intro s hs t ht hfs hft
      have hs' : s = N := by
        by_contra hsN
        have hsN' : s < N := by omega
        simp only [if_pos hsN'] at hfs
        have := hb.lt s hsN'
        omega
      have ht' : t = N := by
        by_contra htN
        have htN' : t < N := by omega
        simp only [if_pos htN'] at hft
        have := hb.lt t htN'
        omega
      omega
    · have hB' : B < c := by omega
      rw [hbm, if_neg (fun e ↦ hBc e.symm), add_zero]
      rcases hb.small B hB' with h1 | h1
      · exact Or.inl h1
      · right
        intro s hs t ht hfs hft
        have hs' : s < N := by
          by_contra hsN
          simp only [if_neg hsN] at hfs
          exact hBc hfs.symm
        have ht' : t < N := by
          by_contra htN
          simp only [if_neg htN] at hft
          exact hBc hft.symm
        simp only [if_pos hs'] at hfs
        simp only [if_pos ht'] at hft
        exact h1 s hs' t ht' hfs hft
  · intro B hB
    rw [hbm, hbm]
    by_cases hB' : B + 1 < c
    · rw [if_neg (show ¬ (c = B) by omega), if_neg (show ¬ (c = B + 1) by omega), add_zero,
        add_zero]
      exact hb.pair B hB'
    · have hB1 : B + 1 = c := by omega
      have hB0 : c - 1 = B := by omega
      rw [if_neg (show ¬ (c = B) by omega), if_pos hB1.symm, add_zero, hB1, hzero, zero_add]
      rw [hB0] at h
      exact h

/-- The greedy construction exists for every positive number of finite dates. -/
lemma exists_isBlocks16 (m : ℕ → ℝ) (hm : ∀ t, 0 ≤ m t) (ρ : ℝ) :
    ∀ {N : ℕ}, 0 < N → ∃ c f rep, IsBlocks16 m ρ N c f rep := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, fun _ _ ↦ one_pos, fun _ _ _ _ ↦ le_rfl,
        fun _ _ ↦ one_pos, fun B hB ↦ by omega, fun B _ ↦ Or.inr fun s hs t ht _ _ ↦ by omega,
        fun B hB ↦ by omega⟩
    · obtain ⟨c, f, rep, hb⟩ := ih h0
      by_cases h : bmass m f N (c - 1) + m N ≤ ρ
      · exact ⟨_, _, _, hb.extend_same hm h⟩
      · exact ⟨_, _, _, hb.extend_new (not_le.1 h)⟩

/-- Pairs of adjacent blocks: the first `2 * a` blocks carry more than `a * ρ`. -/
lemma pairs16 {m : ℕ → ℝ} {ρ : ℝ} {N c : ℕ} {f rep : ℕ → ℕ} (hb : IsBlocks16 m ρ N c f rep) :
    ∀ a, 0 < a → 2 * a ≤ c → (a : ℝ) * ρ < ∑ B ∈ range (2 * a), bmass m f N B := by
  intro a
  induction a with
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | succ a ih =>
    intro _ hac
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have hp := hb.pair (2 * a) (by omega)
    have base : (a : ℝ) * ρ ≤ ∑ B ∈ range (2 * a), bmass m f N B := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simp
      · exact (ih h0 (by omega)).le
    push_cast
    linarith

/-- Blocks for a mass function of total mass at most `2` on planned dates:
at most `k` blocks, each of mass at most `4 / k` or a single date. -/
lemma exists_blocks16 (M : Fin (N + 1) → ℝ) (hM : ∀ x, 0 ≤ M x) (hMs : ∑ x, M x ≤ 2)
    {k : ℕ} (hk : 0 < k) (hN : 0 < N) :
    ∃ c : ℕ, 0 < c ∧ c ≤ k ∧
      ∃ (φ : Fin (N + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (N + 1)),
        Monotone φ ∧ (∀ x, φ x = Fin.last c ↔ x = Fin.last N) ∧ (∀ D, φ (rep D) = D) ∧
        ∀ B, (∑ x, M x * (if φ x = B then 1 else 0) ≤ 4 / k) ∨
          ∀ x y, φ x = B → φ y = B → x = y := by
  set m : ℕ → ℝ := fun t ↦ if h : t < N + 1 then M ⟨t, h⟩ else 0 with hmdef
  have hmM : ∀ x : Fin (N + 1), m x = M x := fun x ↦ by simp only [m, dif_pos x.isLt, Fin.eta]
  have hm0 : ∀ t, 0 ≤ m t := fun t ↦ by
    simp only [m]
    split_ifs
    · exact hM _
    · exact le_rfl
  have htot : ∑ t ∈ range (N + 1), m t = ∑ x, M x := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hmM]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨c, f, rep, hb⟩ := exists_isBlocks16 m hm0 (4 / k) hN
  have hbm0 : ∀ B, 0 ≤ bmass m f N B := fun B ↦
    sum_nonneg fun t _ ↦ ite_nonneg (hm0 t) le_rfl
  have hsplit : ∑ B ∈ range c, bmass m f N B = ∑ t ∈ range N, m t := by
    unfold bmass
    rw [sum_comm]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [sum_ite_eq, if_pos (mem_range.2 (hb.lt t (mem_range.1 ht)))]
  have hle2 : ∑ t ∈ range N, m t ≤ 2 := by
    have : ∑ t ∈ range (N + 1), m t = ∑ t ∈ range N, m t + m N := sum_range_succ _ _
    linarith [hm0 N]
  have hck : c ≤ k := by
    by_contra hck
    obtain ⟨a, ha⟩ : ∃ a, a = (k + 1) / 2 := ⟨_, rfl⟩
    have ha0 : 0 < a := by omega
    have hac : 2 * a ≤ c := by omega
    have hka : (k : ℝ) ≤ 2 * a := by exact_mod_cast (show k ≤ 2 * a by omega)
    have h1 := pairs16 hb a ha0 hac
    have h2 : ∑ B ∈ range (2 * a), bmass m f N B ≤ ∑ B ∈ range c, bmass m f N B :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hac) fun B _ _ ↦ hbm0 B
    have h3 : (2 : ℝ) ≤ a * (4 / k) := by
      rw [mul_div_assoc', le_div_iff₀ hkR]
      linarith
    linarith
  have hlast : ∀ x, blockMap f hb.lt x = Fin.last c ↔ x = Fin.last N := by
    intro x
    rw [Fin.ext_iff, Fin.ext_iff, blockMap_val, Fin.val_last, Fin.val_last]
    have hx := x.isLt
    split_ifs with h1
    · have := hb.lt _ h1
      constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
  refine ⟨c, hb.pos, hck, blockMap f hb.lt, repMap rep hb.rep_lt, ?_, hlast, ?_, ?_⟩
  · intro x y hxy
    rw [Fin.le_iff_val_le_val, blockMap_val, blockMap_val]
    have hxy' : (x : ℕ) ≤ y := hxy
    by_cases hy : (y : ℕ) < N
    · have hx : (x : ℕ) < N := lt_of_le_of_lt hxy' hy
      rw [if_pos hx, if_pos hy]
      exact hb.mono _ _ hxy' hy
    · rw [if_neg hy]
      split_ifs with hx
      · have := hb.lt _ hx
        omega
      · exact le_rfl
  · intro D
    rw [Fin.ext_iff, blockMap_val, repMap_val]
    have hD := D.isLt
    by_cases h1 : (D : ℕ) < c
    · have h2 := hb.rep_lt _ h1
      have h3 := hb.f_rep _ h1
      simp only [if_pos h1, if_pos h2, h3]
    · simp only [if_neg h1, lt_irrefl, if_false]
      omega
  · intro B
    by_cases hB : (B : ℕ) < c
    · have hcond : ∀ x : Fin (N + 1), (blockMap f hb.lt x = B ↔ ((x : ℕ) < N ∧ f x = B)) := by
        intro x
        rw [Fin.ext_iff, blockMap_val]
        by_cases h1 : (x : ℕ) < N
        · rw [if_pos h1]
          simp [h1]
        · rw [if_neg h1]
          constructor
          · intro h
            omega
          · rintro ⟨h2, -⟩
            exact absurd h2 h1
      rcases hb.small B hB with h1 | h1
      · left
        set g : ℕ → ℝ := fun t ↦ m t * (if t < N ∧ f t = B then 1 else 0) with hg
        have hsum : ∑ x, M x * (if blockMap f hb.lt x = B then 1 else 0) =
            ∑ t ∈ range (N + 1), g t := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [hg, ← hmM x]
          exact congrArg _ (if_congr (hcond x) rfl rfl)
        rw [hsum, sum_range_succ]
        have hgN : g N = 0 := by simp [g]
        rw [hgN, add_zero]
        refine le_trans (le_of_eq ?_) h1
        unfold bmass
        refine sum_congr rfl fun t ht ↦ ?_
        simp only [g, mem_range.1 ht, true_and, mul_ite, mul_one, mul_zero]
      · right
        intro x y hx hy
        have hx' := (hcond x).1 hx
        have hy' := (hcond y).1 hy
        exact Fin.ext (h1 x hx'.1 y hy'.1 hx'.2 hy'.2)
    · right
      have hBl : B = Fin.last c := Fin.ext (by have := B.isLt; simp only [Fin.val_last]; omega)
      intro x y hx hy
      rw [hBl, hlast] at hx hy
      rw [hx, hy]

/-- `tie16_le` in terms of the first-block probabilities `qq16`. -/
noncomputable def qq16 (ℓ : Laws n N) (φ : Fin (N + 1) → Fin (c + 1)) (J : Finset (Fin n))
    (B : Fin (c + 1)) : ℝ :=
  ∑ u : Fin n → Fin (N + 1), (∏ j, ℓ j (u j)) * (if J.inf (φ ∘ u) = B then 1 else 0)

lemma tie16_le' {L : Laws n N} (hL : IsLaws L) {φ : Fin (N + 1) → Fin (c + 1)}
    (hmono : Monotone φ) (J : Finset (Fin n)) (B : Fin (c + 1)) :
    ∑ w, pw16 L w * (if tie16 J B (φ ∘ tau16 w) then 1 else 0) ≤ 2 * qq16 (half16 L) φ J B ^ 2 :=
  tie16_le hL hmono J B

lemma qq16_nonneg {ℓ : Laws n N} (hℓ : IsLaws ℓ) (φ : Fin (N + 1) → Fin (c + 1))
    (J : Finset (Fin n)) (B : Fin (c + 1)) : 0 ≤ qq16 ℓ φ J B :=
  sum_nonneg fun u _ ↦ mul_nonneg (weight_nonneg hℓ u) (ite_nonneg zero_le_one le_rfl)

lemma sum_qq16 {ℓ : Laws n N} (hℓ : IsLaws ℓ) (φ : Fin (N + 1) → Fin (c + 1))
    (J : Finset (Fin n)) : ∑ B, qq16 ℓ φ J B = 1 := by
  unfold qq16
  rw [sum_comm]
  simp only [← mul_sum, sum_ite_eq, mem_univ, if_true, mul_one]
  exact sum_weight hℓ

/-- The blocks before `D` and the event of starting at `D` or later partition
the sample space. -/
lemma part16 {ℓ : Laws n N} (hℓ : IsLaws ℓ) (φ : Fin (N + 1) → Fin (c + 1))
    (J : Finset (Fin n)) (D : Fin (c + 1)) :
    ∑ B, (if B < D then qq16 ℓ φ J B else 0) +
      ∑ u : Fin n → Fin (N + 1), (∏ j, ℓ j (u j)) * (if D ≤ J.inf (φ ∘ u) then 1 else 0) = 1 := by
  have h1 : ∑ B, (if B < D then qq16 ℓ φ J B else 0) =
      ∑ u : Fin n → Fin (N + 1), (∏ j, ℓ j (u j)) * (if J.inf (φ ∘ u) < D then 1 else 0) := by
    unfold qq16
    have h2 : ∀ B : Fin (c + 1), (if B < D then ∑ u : Fin n → Fin (N + 1), (∏ j, ℓ j (u j)) *
        (if J.inf (φ ∘ u) = B then (1 : ℝ) else 0) else 0) =
        ∑ u : Fin n → Fin (N + 1), (if B < D then (∏ j, ℓ j (u j)) *
          (if J.inf (φ ∘ u) = B then (1 : ℝ) else 0) else 0) := by
      intro B
      by_cases hB : B < D
      · simp only [if_pos hB]
      · simp only [if_neg hB, sum_const_zero]
    rw [sum_congr rfl fun B _ ↦ h2 B, sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_eq_single (J.inf (φ ∘ u))]
    · by_cases h : J.inf (φ ∘ u) < D
      · simp [h]
      · simp [h]
    · intro B _ hB
      simp [Ne.symm hB]
    · intro h
      exact absurd (mem_univ _) h
  rw [h1, ← sum_add_distrib]
  refine (sum_congr rfl fun u _ ↦ ?_).trans (sum_weight hℓ)
  rw [← mul_add]
  by_cases h : J.inf (φ ∘ u) < D
  · simp [h, not_le.2 h]
  · simp [h, not_lt.1 h]

/-! ### The two smallest entries of a sample -/

/-- The second smallest entry of a sample, counted with multiplicity: the
largest minimum over all players but one. -/
noncomputable def second16 (u : Fin n → Fin (N + 1)) : Fin (N + 1) :=
  univ.sup fun i ↦ (univ.erase i).inf u

/-- Leaving out one player, the earliest remaining entry is the smallest or the
second smallest entry. -/
lemma inf_erase16 (u : Fin n → Fin (N + 1)) (i : Fin n) :
    (univ.erase i).inf u = univ.inf u ∨ (univ.erase i).inf u = second16 u := by
  have hins : univ.inf u = u i ⊓ (univ.erase i).inf u := by
    rw [← Finset.inf_insert, insert_erase (mem_univ i)]
  by_cases h : (univ.erase i).inf u ≤ u i
  · left
    rw [hins, inf_eq_right.2 h]
  · right
    have hlt : u i < (univ.erase i).inf u := not_le.1 h
    refine le_antisymm (Finset.le_sup (f := fun i ↦ (univ.erase i).inf u) (mem_univ i)) ?_
    refine Finset.sup_le fun i' _ ↦ ?_
    by_cases hi : i' = i
    · subst hi
      exact le_rfl
    · exact (Finset.inf_le (mem_erase.2 ⟨Ne.symm hi, mem_univ i⟩)).trans hlt.le

/-- The mass of date `x` as the smallest or the second smallest entry of one
sample from `half16 L`. The total mass is two. -/
noncomputable def wt16 (L : Laws n N) (x : Fin (N + 1)) : ℝ :=
  ∑ u : Fin n → Fin (N + 1), (∏ j, half16 L j (u j)) *
    ((if univ.inf u = x then 1 else 0) + (if second16 u = x then 1 else 0))

lemma wt16_nonneg {L : Laws n N} (hL : IsLaws L) (x : Fin (N + 1)) : 0 ≤ wt16 L x :=
  sum_nonneg fun u _ ↦ mul_nonneg (weight_nonneg (isLaws_half16 hL) u)
    (add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl))

lemma sum_wt16 {L : Laws n N} (hL : IsLaws L) : ∑ x, wt16 L x = 2 := by
  unfold wt16
  rw [sum_comm]
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [← sum_mul, sum_weight (isLaws_half16 hL)]
  norm_num

lemma infcomp16 {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ)
    (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N) (J : Finset (Fin n))
    (u : Fin n → Fin (N + 1)) : J.inf (φ ∘ u) = φ (J.inf u) :=
  (Finset.apply_inf_eq_inf_comp φ (fun _ _ ↦ hmono.map_min) ((hlast _).2 rfl)).symm

/-- For all players or all but one, the probability that the first block of
one sample is `B` is at most the `wt16`-mass of `B`. -/
lemma q16_le {L : Laws n N} (hL : IsLaws L) {φ : Fin (N + 1) → Fin (c + 1)}
    (hmono : Monotone φ) (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N)
    {J : Finset (Fin n)} (hJ : J = univ ∨ ∃ i, J = univ.erase i) (B : Fin (c + 1)) :
    qq16 (half16 L) φ J B ≤ ∑ x, wt16 L x * (if φ x = B then 1 else 0) := by
  have key : ∀ u : Fin n → Fin (N + 1), (if J.inf (φ ∘ u) = B then (1 : ℝ) else 0) ≤
      ∑ x, ((if univ.inf u = x then 1 else 0) + (if second16 u = x then 1 else 0)) *
        (if φ x = B then 1 else 0) := by
    intro u
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
      if_true]
    rw [infcomp16 hmono hlast]
    have h0 : ∀ x : Fin (N + 1), (0 : ℝ) ≤ if φ x = B then 1 else 0 := fun x ↦
      ite_nonneg zero_le_one le_rfl
    have hJ' : J.inf u = univ.inf u ∨ J.inf u = second16 u := by
      rcases hJ with rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact inf_erase16 u i
    rcases hJ' with h | h
    · rw [h]
      linarith [h0 (second16 u)]
    · rw [h]
      linarith [h0 (univ.inf u)]
  calc qq16 (half16 L) φ J B ≤ ∑ u : Fin n → Fin (N + 1), (∏ j, half16 L j (u j)) *
        ∑ x, ((if univ.inf u = x then 1 else 0) + (if second16 u = x then 1 else 0)) *
          (if φ x = B then 1 else 0) :=
        sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (key u)
          (weight_nonneg (isLaws_half16 hL) u)
    _ = _ := by
        unfold wt16
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ ↦ sum_congr rfl fun u _ ↦ ?_
        ring

/-! ### The deviator's own law does not matter for the opponents -/

lemma sum_fac16 (μ : Laws n N) (i : Fin n) (F : (Fin n → Fin (N + 1)) → ℝ)
    (hF : ∀ u x, F (Function.update u i x) = F u) :
    ∑ u : Fin n → Fin (N + 1), (∏ k, μ k (u k)) * F u =
      (∑ x, μ i x) * ∑ u ∈ univ.filter (fun u : Fin n → Fin (N + 1) ↦ u i = 0),
        (∏ k ∈ univ.erase i, μ k (u k)) * F u := by
  have hsplit : ∀ u : Fin n → Fin (N + 1),
      ∏ k, μ k (u k) = μ i (u i) * ∏ k ∈ univ.erase i, μ k (u k) :=
    fun u ↦ (mul_prod_erase univ (fun k ↦ μ k (u k)) (mem_univ i)).symm
  have hw : ∀ (u : Fin n → Fin (N + 1)) x, ∏ k ∈ univ.erase i, μ k (Function.update u i x k) =
      ∏ k ∈ univ.erase i, μ k (u k) := by
    intro u x
    refine prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [← sum_fiberwise univ (fun u : Fin n → Fin (N + 1) ↦ u i), sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  have h1 : ∀ u ∈ univ.filter (fun u : Fin n → Fin (N + 1) ↦ u i = x),
      (∏ k, μ k (u k)) * F u = μ i x * ((∏ k ∈ univ.erase i, μ k (u k)) * F u) := by
    intro u hu
    rw [hsplit, (mem_filter.1 hu).2]
    ring
  rw [sum_congr rfl h1, ← mul_sum, sum_fibre_eq i (fun u ↦ (∏ k ∈ univ.erase i, μ k (u k)) * F u)
    (fun u z ↦ by simp only [hw, hF]) x 0]

lemma sum_off16 (μ μ' : Laws n N) (i : Fin n) (h : ∀ j, j ≠ i → μ' j = μ j)
    (hs : ∑ x, μ' i x = ∑ x, μ i x) (F : (Fin n → Fin (N + 1)) → ℝ)
    (hF : ∀ u x, F (Function.update u i x) = F u) :
    ∑ u : Fin n → Fin (N + 1), (∏ k, μ' k (u k)) * F u =
      ∑ u : Fin n → Fin (N + 1), (∏ k, μ k (u k)) * F u := by
  rw [sum_fac16 μ' i F hF, sum_fac16 μ i F hF, hs]
  congr 1
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  exact prod_congr rfl fun k hk ↦ by rw [h k (ne_of_mem_erase hk)]

lemma half16_update (L : Laws n N) (i : Fin n) (v : Fin (N + 1) → ℝ) (j : Fin n) (hj : j ≠ i) :
    half16 (Function.update L i v) j = half16 L j := by
  funext x
  simp only [half16, tail16, Function.update_of_ne hj]

lemma inf_update16 (φ : Fin (N + 1) → Fin (c + 1)) (u : Fin n → Fin (N + 1)) (i : Fin n)
    (x : Fin (N + 1)) :
    (univ.erase i).inf (φ ∘ Function.update u i x) = (univ.erase i).inf (φ ∘ u) :=
  Finset.inf_congr rfl fun j hj ↦ by
    simp only [Function.comp_apply, Function.update_of_ne (ne_of_mem_erase hj)]

lemma qq16_update {L : Laws n N} (hL : IsLaws L) (i : Fin n) (x0 : Fin (N + 1))
    (φ : Fin (N + 1) → Fin (c + 1)) (B : Fin (c + 1)) :
    qq16 (half16 (Function.update L i (point x0))) φ (univ.erase i) B =
      qq16 (half16 L) φ (univ.erase i) B :=
  sum_off16 (half16 L) (half16 (Function.update L i (point x0))) i
    (fun j hj ↦ half16_update L i _ j hj)
    (by rw [sum_half16 (isLaws_update_point hL i x0), sum_half16 hL]) _
    (fun u x ↦ by simp only [inf_update16])

/-! ### Where merging can change the first coalition -/

/-- Block `B` consists of at most one date. -/
abbrev sing16 (φ : Fin (N + 1) → Fin (c + 1)) (B : Fin (c + 1)) : Prop :=
  ∀ x y, φ x = B → φ y = B → x = y

/-- A change of the first coalition needs two players with different dates in
the first occupied block. -/
lemma split16 {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ)
    (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N) {d : Fin n → Fin (N + 1)}
    (hd : first (φ ∘ d) ≠ first d) :
    ∃ p q, p ≠ q ∧ d p ≠ d q ∧ φ (d q) = φ (d p) ∧ φ (d p) ≠ Fin.last c ∧
      ∀ k, φ (d p) ≤ φ (d k) := by
  have hsub : first d ⊆ first (φ ∘ d) := by
    intro p hp
    simp only [first, mem_filter, mem_univ, true_and, Function.comp_apply] at hp ⊢
    exact ⟨fun h ↦ hp.1 ((hlast _).1 h), fun k ↦ hmono (hp.2 k)⟩
  have hnot : ¬ first (φ ∘ d) ⊆ first d := fun h ↦ hd (Subset.antisymm h hsub)
  obtain ⟨p, hp, hpn⟩ := not_subset.1 hnot
  simp only [first, mem_filter, mem_univ, true_and, Function.comp_apply, not_and, not_forall,
    not_le] at hp hpn
  obtain ⟨q, hq⟩ := hpn (fun h ↦ hp.1 ((hlast _).2 h))
  have hB : φ (d q) = φ (d p) := le_antisymm (hmono hq.le) (hp.2 q)
  have hpq : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hq
  exact ⟨p, q, hpq, hq.ne', hB, hp.1, hp.2⟩

/-- Under prescribed play a change of the first coalition is a tie of all
players in a block with several dates. -/
lemma ind_pres16 {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ)
    (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N) (d : Fin n → Fin (N + 1)) :
    (if first (φ ∘ d) ≠ first d then (1 : ℝ) else 0) ≤
      ∑ B, (if sing16 φ B then 0 else 1) * (if tie16 univ B (φ ∘ d) then 1 else 0) := by
  have hnn : ∀ B, (0 : ℝ) ≤ (if sing16 φ B then 0 else 1) *
      (if tie16 univ B (φ ∘ d) then 1 else 0) :=
    fun B ↦ mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  by_cases h : first (φ ∘ d) ≠ first d
  · rw [if_pos h]
    obtain ⟨p, q, hpq, hdpq, hB, -, hmin⟩ := split16 hmono hlast h
    have hs : ¬ sing16 φ (φ (d p)) := fun hs ↦ hdpq (hs _ _ rfl hB)
    have ht : tie16 univ (φ (d p)) (φ ∘ d) :=
      ⟨fun k _ ↦ hmin k, p, mem_univ p, q, mem_univ q, hpq, rfl, hB⟩
    calc (1 : ℝ) = (if sing16 φ (φ (d p)) then 0 else 1) *
          (if tie16 univ (φ (d p)) (φ ∘ d) then 1 else 0) := by
          rw [if_neg hs, if_pos ht, one_mul]
      _ ≤ _ := single_le_sum (f := fun B ↦ (if sing16 φ B then (0 : ℝ) else 1) *
          (if tie16 univ B (φ ∘ d) then 1 else 0)) (fun B _ ↦ hnn B) (mem_univ _)
  · rw [if_neg h]
    exact sum_nonneg fun B _ ↦ hnn B

/-- Against a deviator `i` with date `x0` in block `D`, a change of the first
coalition is a tie of opponents in a block before `D` with several dates, or
the opponents start in `D` and `D` has several dates. -/
lemma ind_dev16 {φ : Fin (N + 1) → Fin (c + 1)} (hmono : Monotone φ)
    (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N) {i : Fin n} {D : Fin (c + 1)}
    {x0 : Fin (N + 1)} (hx0 : φ x0 = D) (d : Fin n → Fin (N + 1)) (hd : d i = x0) :
    (if first (φ ∘ d) ≠ first d then (1 : ℝ) else 0) ≤
      ∑ B, (if B < D then (if sing16 φ B then 0 else 1) else 0) *
          (if tie16 (univ.erase i) B (φ ∘ d) then 1 else 0) +
        (if sing16 φ D then 0 else 1) * (if (univ.erase i).inf (φ ∘ d) = D then 1 else 0) := by
  have hnn : ∀ B, (0 : ℝ) ≤ (if B < D then (if sing16 φ B then 0 else 1) else 0) *
      (if tie16 (univ.erase i) B (φ ∘ d) then 1 else 0) :=
    fun B ↦ mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hnn2 : (0 : ℝ) ≤ (if sing16 φ D then 0 else 1) *
      (if (univ.erase i).inf (φ ∘ d) = D then 1 else 0) :=
    mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hS : (0 : ℝ) ≤ ∑ B, (if B < D then (if sing16 φ B then 0 else 1) else 0) *
      (if tie16 (univ.erase i) B (φ ∘ d) then 1 else 0) := sum_nonneg fun B _ ↦ hnn B
  by_cases h : first (φ ∘ d) ≠ first d
  · rw [if_pos h]
    obtain ⟨p, q, hpq, hdpq, hB, -, hmin⟩ := split16 hmono hlast h
    have hBD : φ (d p) ≤ D := by
      have := hmin i
      rwa [hd, hx0] at this
    have atD : ∀ j ∈ univ.erase i, φ (d p) = D → φ (d j) = D → ¬ sing16 φ D →
        (1 : ℝ) ≤ (if sing16 φ D then 0 else 1) *
          (if (univ.erase i).inf (φ ∘ d) = D then 1 else 0) := by
      intro j hj hpD hjD hs
      have hinf : (univ.erase i).inf (φ ∘ d) = D :=
        inf_eq16 (fun k _ ↦ by rw [← hpD]; exact hmin k) hj hjD
      rw [if_neg hs, if_pos hinf, one_mul]
    by_cases hpi : p = i
    · have hpD : φ (d p) = D := by rw [hpi, hd, hx0]
      have hqJ : q ∈ univ.erase i := mem_erase.2 ⟨fun h ↦ hpq (hpi.trans h.symm), mem_univ q⟩
      have hs : ¬ sing16 φ D := fun hs ↦ hdpq (hs _ _ hpD (hB.trans hpD))
      linarith [atD q hqJ hpD (hB.trans hpD) hs]
    · have hpJ : p ∈ univ.erase i := mem_erase.2 ⟨hpi, mem_univ p⟩
      by_cases hqi : q = i
      · have hqD : φ (d q) = D := by rw [hqi, hd, hx0]
        have hpD : φ (d p) = D := hB.symm.trans hqD
        have hs : ¬ sing16 φ D := fun hs ↦ hdpq (hs _ _ hpD hqD)
        linarith [atD p hpJ hpD hpD hs]
      · have hqJ : q ∈ univ.erase i := mem_erase.2 ⟨hqi, mem_univ q⟩
        have hs : ¬ sing16 φ (φ (d p)) := fun hs ↦ hdpq (hs _ _ rfl hB)
        rcases lt_or_eq_of_le hBD with hlt | heq
        · have ht : tie16 (univ.erase i) (φ (d p)) (φ ∘ d) :=
            ⟨fun k _ ↦ hmin k, p, hpJ, q, hqJ, hpq, rfl, hB⟩
          have h1 : (1 : ℝ) ≤ ∑ B, (if B < D then (if sing16 φ B then 0 else 1) else 0) *
              (if tie16 (univ.erase i) B (φ ∘ d) then 1 else 0) := by
            calc (1 : ℝ) = (if φ (d p) < D then (if sing16 φ (φ (d p)) then 0 else 1) else 0) *
                  (if tie16 (univ.erase i) (φ (d p)) (φ ∘ d) then 1 else 0) := by
                  rw [if_pos hlt, if_neg hs, if_pos ht, one_mul]
              _ ≤ _ := single_le_sum (f := fun B ↦ (if B < D then (if sing16 φ B then (0 : ℝ)
                  else 1) else 0) * (if tie16 (univ.erase i) B (φ ∘ d) then 1 else 0))
                  (fun B _ ↦ hnn B) (mem_univ _)
          linarith
        · have hs' : ¬ sing16 φ D := by rw [← heq]; exact hs
          linarith [atD p hpJ heq heq hs']
  · rw [if_neg h]
    linarith

/-! ### The probability of a change -/

lemma ind_min16 (a b D : Fin (c + 1)) :
    (if min a b = D then (1 : ℝ) else 0) ≤
      (if a = D then 1 else 0) * (if D ≤ b then 1 else 0) +
        (if D ≤ a then 1 else 0) * (if b = D then 1 else 0) := by
  have h0 : ∀ p : Prop, [Decidable p] → (0 : ℝ) ≤ if p then 1 else 0 := fun p _ ↦
    ite_nonneg zero_le_one le_rfl
  by_cases h : min a b = D
  · rw [if_pos h]
    have ha : D ≤ a := by rw [← h]; exact min_le_left a b
    have hb : D ≤ b := by rw [← h]; exact min_le_right a b
    rcases min_choice a b with h' | h'
    · rw [if_pos (h'.symm.trans h), if_pos hb, one_mul]
      nlinarith [h0 (D ≤ a), h0 (b = D)]
    · rw [if_pos (h'.symm.trans h), if_pos ha, one_mul]
      nlinarith [h0 (a = D), h0 (D ≤ b)]
  · rw [if_neg h]
    exact add_nonneg (mul_nonneg (h0 _) (h0 _)) (mul_nonneg (h0 _) (h0 _))

/-- The probability that the opponents start in block `D` is at most twice the
probability that one sample starts in `D` times the probability that one
sample starts in `D` or later. -/
lemma first16_le {L : Laws n N} (hL : IsLaws L) {φ : Fin (N + 1) → Fin (c + 1)}
    (hmono : Monotone φ) (J : Finset (Fin n)) (D : Fin (c + 1)) :
    ∑ w, pw16 L w * (if J.inf (φ ∘ tau16 w) = D then 1 else 0) ≤
      2 * qq16 (half16 L) φ J D * ∑ u : Fin n → Fin (N + 1), (∏ j, half16 L j (u j)) *
        (if D ≤ J.inf (φ ∘ u) then 1 else 0) := by
  have hω : ∀ w, 0 ≤ pw16 L w := fun w ↦ prod_nonneg fun j _ ↦
    mul_nonneg (half16_nonneg hL j _) (half16_nonneg hL j _)
  have hinf : ∀ w : Fin n → Fin (N + 1) × Fin (N + 1), J.inf (φ ∘ tau16 w) =
      min (J.inf (φ ∘ fun j ↦ (w j).1)) (J.inf (φ ∘ fun j ↦ (w j).2)) := by
    intro w
    have : φ ∘ tau16 w = (φ ∘ fun j ↦ (w j).1) ⊓ (φ ∘ fun j ↦ (w j).2) :=
      funext fun j ↦ hmono.map_min
    rw [this, Finset.inf_inf]
  have h1 : ∑ w, pw16 L w * ((if J.inf (φ ∘ fun j ↦ (w j).1) = D then (1 : ℝ) else 0) *
      (if D ≤ J.inf (φ ∘ fun j ↦ (w j).2) then 1 else 0)) =
      qq16 (half16 L) φ J D * ∑ u : Fin n → Fin (N + 1), (∏ j, half16 L j (u j)) *
        (if D ≤ J.inf (φ ∘ u) then 1 else 0) :=
    sum_pair16 (half16 L) (half16 L) (fun u ↦ if J.inf (φ ∘ u) = D then (1 : ℝ) else 0)
      (fun u ↦ if D ≤ J.inf (φ ∘ u) then (1 : ℝ) else 0)
  have h2 : ∑ w, pw16 L w * ((if D ≤ J.inf (φ ∘ fun j ↦ (w j).1) then (1 : ℝ) else 0) *
      (if J.inf (φ ∘ fun j ↦ (w j).2) = D then 1 else 0)) =
      (∑ u : Fin n → Fin (N + 1), (∏ j, half16 L j (u j)) *
        (if D ≤ J.inf (φ ∘ u) then 1 else 0)) * qq16 (half16 L) φ J D :=
    sum_pair16 (half16 L) (half16 L) (fun u ↦ if D ≤ J.inf (φ ∘ u) then (1 : ℝ) else 0)
      (fun u ↦ if J.inf (φ ∘ u) = D then (1 : ℝ) else 0)
  calc _ ≤ ∑ w, pw16 L w * ((if J.inf (φ ∘ fun j ↦ (w j).1) = D then (1 : ℝ) else 0) *
        (if D ≤ J.inf (φ ∘ fun j ↦ (w j).2) then 1 else 0) +
        (if D ≤ J.inf (φ ∘ fun j ↦ (w j).1) then (1 : ℝ) else 0) *
        (if J.inf (φ ∘ fun j ↦ (w j).2) = D then 1 else 0)) :=
        sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (by rw [hinf w]; exact ind_min16 _ _ _)
          (hω w)
    _ = _ := by
        rw [sum_congr rfl fun w _ ↦ mul_add _ _ _, sum_add_distrib, h1, h2]
        ring

/-- Under prescribed play the first coalition changes with probability at
most `2 * ρ`. -/
lemma prob16_pres {L : Laws n N} (hL : IsLaws L) {φ : Fin (N + 1) → Fin (c + 1)}
    (hmono : Monotone φ) (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hblk : ∀ B, (∑ x, wt16 L x * (if φ x = B then 1 else 0) ≤ ρ) ∨ sing16 φ B) :
    ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) * (if first (φ ∘ d) ≠ first d then 1 else 0)
      ≤ 2 * ρ := by
  have hℓ := isLaws_half16 hL
  calc _ ≤ ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) *
        ∑ B, (if sing16 φ B then 0 else 1) * (if tie16 univ B (φ ∘ d) then 1 else 0) :=
        sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (ind_pres16 hmono hlast d)
          (weight_nonneg hL d)
    _ = ∑ B, (if sing16 φ B then 0 else 1) * ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) *
          (if tie16 univ B (φ ∘ d) then 1 else 0) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun B _ ↦ sum_congr rfl fun d _ ↦ ?_
        ring
    _ = ∑ B, (if sing16 φ B then 0 else 1) *
          ∑ w, pw16 L w * (if tie16 univ B (φ ∘ tau16 w) then 1 else 0) := by
        refine sum_congr rfl fun B _ ↦ ?_
        rw [sum_two16 hL (fun d ↦ if tie16 univ B (φ ∘ d) then 1 else 0)]
    _ ≤ ∑ B, 2 * ρ * qq16 (half16 L) φ univ B := by
        refine sum_le_sum fun B _ ↦ ?_
        have hq0 := qq16_nonneg hℓ φ univ B
        have ht := tie16_le' hL hmono univ B
        by_cases hs : sing16 φ B
        · rw [if_pos hs, zero_mul]
          exact mul_nonneg (mul_nonneg zero_le_two hρ) hq0
        · rw [if_neg hs, one_mul]
          have hq : qq16 (half16 L) φ univ B ≤ ρ :=
            (q16_le hL hmono hlast (Or.inl rfl) B).trans ((hblk B).resolve_right hs)
          refine ht.trans ?_
          nlinarith [mul_le_mul_of_nonneg_left hq hq0]
    _ = 2 * ρ := by rw [← mul_sum, sum_qq16 hℓ, mul_one]

/-- Against a deviator `i` with date `x0` in block `D`, the first coalition
changes with probability at most `2 * ρ`. -/
lemma prob16_dev {L : Laws n N} (hL : IsLaws L) {φ : Fin (N + 1) → Fin (c + 1)}
    (hmono : Monotone φ) (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hblk : ∀ B, (∑ x, wt16 L x * (if φ x = B then 1 else 0) ≤ ρ) ∨ sing16 φ B)
    (i : Fin n) {D : Fin (c + 1)} {x0 : Fin (N + 1)} (hx0 : φ x0 = D) :
    ∑ d : Fin n → Fin (N + 1), (∏ j, Function.update L i (point x0) j (d j)) *
      (if first (φ ∘ d) ≠ first d then 1 else 0) ≤ 2 * ρ := by
  have hL' : IsLaws (Function.update L i (point x0)) := isLaws_update_point hL i x0
  have hℓ' := isLaws_half16 hL'
  have hq : ∀ B, ¬ sing16 φ B →
      qq16 (half16 (Function.update L i (point x0))) φ (univ.erase i) B ≤ ρ := fun B hs ↦ by
    rw [qq16_update hL i x0 φ B]
    exact (q16_le hL hmono hlast (Or.inr ⟨i, rfl⟩) B).trans ((hblk B).resolve_right hs)
  set cB : Fin (c + 1) → ℝ := fun B ↦ if B < D then (if sing16 φ B then 0 else 1) else 0
    with hcB
  set sD : ℝ := if sing16 φ D then 0 else 1 with hsD
  set F : (Fin n → Fin (N + 1)) → ℝ := fun d ↦
    ∑ B, cB B * (if tie16 (univ.erase i) B (φ ∘ d) then 1 else 0) +
      sD * (if (univ.erase i).inf (φ ∘ d) = D then 1 else 0) with hF
  set a' : ℝ := ∑ u : Fin n → Fin (N + 1), (∏ j, half16 (Function.update L i (point x0)) j (u j)) *
    (if D ≤ (univ.erase i).inf (φ ∘ u) then 1 else 0) with ha'
  have ha0 : 0 ≤ a' := sum_nonneg fun u _ ↦ mul_nonneg (weight_nonneg hℓ' u)
    (ite_nonneg zero_le_one le_rfl)
  calc _ ≤ ∑ d : Fin n → Fin (N + 1), (∏ j, Function.update L i (point x0) j (d j)) * F d := by
        refine sum_le_sum fun d _ ↦ ?_
        by_cases hd : d i = x0
        · exact mul_le_mul_of_nonneg_left (ind_dev16 hmono hlast hx0 d hd) (weight_nonneg hL' d)
        · have h0 : ∏ j, Function.update L i (point x0) j (d j) = 0 :=
            prod_eq_zero (mem_univ i) (by simp [point, hd])
          rw [h0, zero_mul, zero_mul]
    _ = ∑ w, pw16 (Function.update L i (point x0)) w * F (tau16 w) := sum_two16 hL' F
    _ = ∑ B, cB B * ∑ w, pw16 (Function.update L i (point x0)) w *
          (if tie16 (univ.erase i) B (φ ∘ tau16 w) then 1 else 0) +
        sD * ∑ w, pw16 (Function.update L i (point x0)) w *
          (if (univ.erase i).inf (φ ∘ tau16 w) = D then 1 else 0) := by
        simp only [F, mul_add, sum_add_distrib, mul_sum]
        congr 1
        · rw [sum_comm]
          exact sum_congr rfl fun B _ ↦ sum_congr rfl fun w _ ↦ by ring
        · exact sum_congr rfl fun w _ ↦ by ring
    _ ≤ ∑ B, 2 * ρ * (if B < D then
          qq16 (half16 (Function.update L i (point x0))) φ (univ.erase i) B else 0) +
        2 * ρ * a' := by
        refine add_le_add (sum_le_sum fun B _ ↦ ?_) ?_
        · by_cases hB : B < D
          · simp only [cB, if_pos hB]
            have ht := tie16_le' hL' hmono (univ.erase i) B
            have hq0 := qq16_nonneg hℓ' φ (univ.erase i) B
            by_cases hs : sing16 φ B
            · rw [if_pos hs, zero_mul]
              exact mul_nonneg (mul_nonneg zero_le_two hρ) hq0
            · rw [if_neg hs, one_mul]
              refine ht.trans ?_
              nlinarith [mul_le_mul_of_nonneg_left (hq B hs) hq0]
          · simp only [cB, if_neg hB, zero_mul, mul_zero, le_refl]
        · have hR := first16_le hL' hmono (univ.erase i) D
          have hq0 := qq16_nonneg hℓ' φ (univ.erase i) D
          by_cases hs : sing16 φ D
          · simp only [sD, if_pos hs, zero_mul]
            exact mul_nonneg (mul_nonneg zero_le_two hρ) ha0
          · simp only [sD, if_neg hs, one_mul]
            refine hR.trans ?_
            nlinarith [mul_le_mul_of_nonneg_right (hq D hs) ha0]
    _ = 2 * ρ := by rw [← mul_sum, ← mul_add, part16 hℓ' φ (univ.erase i) D, mul_one]

/-- **Merging dates at a cost independent of the number of players.** For
every `k > 0`, the planned dates of a profile can be merged into `c ≤ k`
consecutive blocks by a monotone map `φ` with representatives `rep`, such that
the prescribed payoff and the payoff of every deviation to a block (compared
with the deviation to its representative) move by at most `8 * W / k`. -/
theorem merge16 (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W)
    {k : ℕ} (hk : 0 < k) {N : ℕ} (hN : 0 < N) {L : Laws n N} (hL : IsLaws L) :
    ∃ c, 0 < c ∧ c ≤ k ∧ ∃ (φ : Fin (N + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (N + 1)),
      Monotone φ ∧ (∀ x, φ x = Fin.last c ↔ x = Fin.last N) ∧ (∀ D, φ (rep D) = D) ∧
      (∀ i, |dpay r (push φ L) i - dpay r L i| ≤ 8 * W / k) ∧
      (∀ i D, |dpay r (Function.update (push φ L) i (point D)) i -
               dpay r (Function.update L i (point (rep D))) i| ≤ 8 * W / k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ : (0 : ℝ) ≤ 4 / k := by positivity
  obtain ⟨c, hc0, hck, φ, rep, hmono, hlast, hrep, hblk⟩ :=
    exists_blocks16 (wt16 L) (wt16_nonneg hL) (le_of_eq (sum_wt16 hL)) hk hN
  have hW0 : ∀ i : Fin n, 0 ≤ W := fun i ↦ by
    have := hW i {i} {i} (singleton_ne_empty i) (singleton_ne_empty i)
    rwa [sub_self] at this
  have hfin : ∀ P : ℝ, P ≤ 2 * (4 / k) → ∀ i : Fin n, W * P ≤ 8 * W / k := fun P hP i ↦
    calc W * P ≤ W * (2 * (4 / k)) := mul_le_mul_of_nonneg_left hP (hW0 i)
      _ = 8 * W / k := by ring
  refine ⟨c, hc0, hck, φ, rep, hmono, hlast, hrep, ?_, ?_⟩
  · intro i
    exact (abs_dpay_push_sub_le r hW hlast hL i).trans
      (hfin _ (prob16_pres hL hmono hlast hρ hblk) i)
  · intro i D
    have hpush := push_update_point φ L i (rep D)
    rw [hrep] at hpush
    rw [← hpush]
    exact (abs_dpay_push_sub_le r hW hlast (isLaws_update_point hL i (rep D)) i).trans
      (hfin _ (prob16_dev hL hmono hlast hρ hblk i (hrep D)) i)

end Sublevel.Dates
