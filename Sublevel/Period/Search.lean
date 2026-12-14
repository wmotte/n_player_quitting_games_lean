import Sublevel.Period.MergeBn

/-!
# A finite search for rational data

Subsection "A finite search for rational data" in Section 6 of
`paper/n_player_periodic_equilibria.tex`, bounded case. Take `k` with
`g = ε - B_n W/k > 0` and merge a bounded profile with gain below `g/4`.
Round each player's first `c - 1` date masses down to multiples of `1/N`
and put the remainder at the last finite date (`round_law`). Changing one
player's law changes every payoff by at most `W/2` times the `ℓ¹` distance
of the laws (`abs_dpay_sub_le`), and the rounding moves each law by at most
`2(c - 1)/N` in `ℓ¹`. For `N > 4nkW/g` the repeated grid profile is an
`ε`-equilibrium (`finite_search_Bn`; `finite_search` with `4n` in place of
`B_n`, `finite_search_of` for any merging constant).

`isEpsEq_perOf_iff` says that for the repetition `perOf c L` of laws
without mass at "never" it suffices to test the `c` dates and "never" for
each player, so the search over the finitely many grid laws is a finite
list of finite checks.
-/

namespace Sublevel

open Finset Function Dates Periodic

variable {n : ℕ}

namespace Dates

/-! ### Rounding one law -/

/-- Round the masses on `Z` down to multiples of `1/N` and put the remainder
at `z`. -/
lemma round_law {α : Type*} [Fintype α] [DecidableEq α] {a : α → ℝ} (ha0 : ∀ x, 0 ≤ a x)
    (ha1 : ∑ x, a x = 1) {z : α} {Z : Finset α} (hz : z ∉ Z)
    (hsupp : ∀ x, x ∉ Z → x ≠ z → a x = 0) {N : ℕ} (hN : 0 < N) :
    ∃ b : α → ℝ, (∀ x, 0 ≤ b x) ∧ ∑ x, b x = 1 ∧ (∀ x, ∃ m : ℕ, b x = m / N) ∧
      (∀ x, x ∉ Z → x ≠ z → b x = 0) ∧ ∑ x, |b x - a x| ≤ 2 * Z.card / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set f : α → ℕ := fun y ↦ ⌊N * a y⌋₊ with hfdef
  have hf1 : ∀ y, (f y : ℝ) ≤ N * a y := fun y ↦ Nat.floor_le (mul_nonneg hNr.le (ha0 y))
  have hf2 : ∀ y, N * a y < f y + 1 := fun y ↦ Nat.lt_floor_add_one _
  set e : α → ℝ := fun y ↦ a y - f y / N with hedef
  have he0 : ∀ y, 0 ≤ e y := fun y ↦ by
    simp only [e]
    rw [sub_nonneg, div_le_iff₀ hNr]
    linarith [hf1 y]
  have he1 : ∀ y, e y ≤ 1 / N := fun y ↦ by
    have h : a y < (f y + 1) / N := by rw [lt_div_iff₀ hNr]; linarith [hf2 y]
    have h' : ((f y : ℝ) + 1) / N = f y / N + 1 / N := by ring
    simp only [e]
    linarith
  have hsplit : ∀ g : α → ℝ, (∀ x, x ∉ Z → x ≠ z → g x = 0) →
      ∑ x, g x = g z + ∑ x ∈ Z, g x := by
    intro g hg
    rw [← sum_insert hz]
    refine (sum_subset (subset_univ _) fun x _ hx ↦ hg x (fun h ↦ hx (mem_insert_of_mem h))
      fun h ↦ hx (by rw [h]; exact mem_insert_self z Z)).symm
  have hZa : ∑ y ∈ Z, a y ≤ 1 := by
    have := hsplit a hsupp
    linarith [ha0 z]
  have hsumZ : ∑ y ∈ Z, (f y : ℝ) ≤ N := by
    calc ∑ y ∈ Z, (f y : ℝ) ≤ ∑ y ∈ Z, N * a y := sum_le_sum fun y _ ↦ hf1 y
      _ = N * ∑ y ∈ Z, a y := (mul_sum _ _ _).symm
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left hZa hNr.le
      _ = N := mul_one _
  have hsumZn : ∑ y ∈ Z, f y ≤ N := by exact_mod_cast hsumZ
  set b : α → ℝ := fun x ↦
    if x ∈ Z then f x / N else if x = z then 1 - ∑ y ∈ Z, (f y : ℝ) / N else 0 with hbdef
  have hbz : b z = a z + ∑ y ∈ Z, e y := by
    have h1 : b z = 1 - ∑ y ∈ Z, (f y : ℝ) / N := by simp [b, hz]
    have h2 : ∑ y ∈ Z, e y = ∑ y ∈ Z, a y - ∑ y ∈ Z, (f y : ℝ) / N := sum_sub_distrib _ _
    have := hsplit a hsupp
    rw [h1, h2]
    linarith
  have hbZ : ∀ x ∈ Z, b x = a x - e x := fun x hx ↦ by simp [b, hx, e]
  have hbo : ∀ x, x ∉ Z → x ≠ z → b x = 0 := fun x h1 h2 ↦ by simp [b, h1, h2]
  refine ⟨b, fun x ↦ ?_, ?_, fun x ↦ ?_, hbo, ?_⟩
  · by_cases hx : x ∈ Z
    · simp only [b, if_pos hx]; positivity
    · by_cases hxz : x = z
      · subst hxz; rw [hbz]; linarith [ha0 x, sum_nonneg fun y (_ : y ∈ Z) ↦ he0 y]
      · rw [hbo x hx hxz]
  · rw [hsplit b hbo, hbz, sum_congr rfl hbZ]
    have h3 : ∑ x ∈ Z, (a x - e x) = ∑ x ∈ Z, a x - ∑ x ∈ Z, e x := sum_sub_distrib _ _
    have := hsplit a hsupp
    linarith
  · by_cases hx : x ∈ Z
    · exact ⟨f x, by simp [b, hx]⟩
    · by_cases hxz : x = z
      · refine ⟨N - ∑ y ∈ Z, f y, ?_⟩
        subst hxz
        have h1 : b x = 1 - ∑ y ∈ Z, (f y : ℝ) / N := by simp [b, hx]
        rw [h1, Nat.cast_sub hsumZn, Nat.cast_sum, sub_div, div_self hNr.ne', sum_div]
      · exact ⟨0, by simp [b, hx, hxz]⟩
  · have hg : ∀ x, x ∉ Z → x ≠ z → |b x - a x| = 0 := fun x h1 h2 ↦ by
      rw [hbo x h1 h2, hsupp x h1 h2]; simp
    rw [hsplit _ hg, hbz]
    have h1 : ∑ x ∈ Z, |b x - a x| = ∑ x ∈ Z, e x := sum_congr rfl fun x hx ↦ by
      rw [hbZ x hx, show a x - e x - a x = -e x by ring, abs_neg, abs_of_nonneg (he0 x)]
    rw [h1, show a z + ∑ y ∈ Z, e y - a z = ∑ y ∈ Z, e y by ring,
      abs_of_nonneg (sum_nonneg fun y _ ↦ he0 y)]
    have h2 : ∑ y ∈ Z, e y ≤ Z.card * (1 / N) := by
      calc ∑ y ∈ Z, e y ≤ ∑ _y ∈ Z, (1 / N : ℝ) := sum_le_sum fun y _ ↦ he1 y
        _ = Z.card * (1 / N) := by rw [sum_const, nsmul_eq_mul]
    have e2 : (2 : ℝ) * Z.card / N = 2 * (Z.card * (1 / N)) := by ring
    rw [e2]
    linarith

/-! ### Changing the laws -/

variable {N : ℕ}

/-- If player `j` plans a finite date for sure, everybody's payoff is a
mixture of payoffs of nonempty quitting sets, so two such payoffs differ by
at most `W`. -/
lemma dpay_point_sub_le (r : Finset (Fin n) → E n) {L : Laws n N} (hL : IsLaws L) {i : Fin n}
    {W : ℝ} (hW : ∀ S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) (j : Fin n)
    {x y : Fin (N + 1)} (hx : x ≠ Fin.last N) (hy : y ≠ Fin.last N) :
    dpay r (update L j (point x)) i - dpay r (update L j (point y)) i ≤ W := by
  have hA := isLaws_update_point hL j x
  have hB := isLaws_update_point hL j y
  have hne : ∀ z, z ≠ Fin.last N → ∀ d : Fin n → Fin (N + 1),
      (∏ l, update L j (point z) l (d l)) ≠ 0 → first d ≠ ∅ := by
    intro z hz d hd hf
    rw [first_eq_empty_iff] at hf
    apply hd
    refine prod_eq_zero (mem_univ j) ?_
    rw [update_self, point, if_neg]
    rw [hf j]
    exact fun h ↦ hz h.symm
  set wA : (Fin n → Fin (N + 1)) → ℝ := fun d ↦ ∏ l, update L j (point x) l (d l) with hwA
  set wB : (Fin n → Fin (N + 1)) → ℝ := fun d ↦ ∏ l, update L j (point y) l (d l) with hwB
  set v : (Fin n → Fin (N + 1)) → ℝ := fun d ↦ r (first d) i with hv
  have hdA : dpay r (update L j (point x)) i = ∑ d, wA d * v d := by
    simp [dpay, Finset.sum_apply, smul_eq_mul, wA, v]
  have hdB : dpay r (update L j (point y)) i = ∑ d, wB d * v d := by
    simp [dpay, Finset.sum_apply, smul_eq_mul, wB, v]
  have sA : ∑ d, wA d = 1 := sum_weight hA
  have sB : ∑ d, wB d = 1 := sum_weight hB
  have e1 : ∑ d, ∑ d', wA d * wB d' * v d = (∑ d, wA d * v d) * ∑ d', wB d' := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun d _ ↦ sum_congr rfl fun d' _ ↦ by ring
  have e2 : ∑ d, ∑ d', wA d * wB d' * v d' = (∑ d, wA d) * ∑ d', wB d' * v d' := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun d _ ↦ sum_congr rfl fun d' _ ↦ by ring
  have e3 : ∑ d, ∑ d', wA d * wB d' * W = W := by
    have : ∑ d, ∑ d', wA d * wB d' * W = (∑ d, wA d) * ∑ d', wB d' * W := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun d _ ↦ sum_congr rfl fun d' _ ↦ by ring
    rw [this, sA, ← sum_mul, sB]
    ring
  have hle : ∑ d, ∑ d', wA d * wB d' * (v d - v d') ≤ ∑ d, ∑ d', wA d * wB d' * W := by
    refine sum_le_sum fun d _ ↦ sum_le_sum fun d' _ ↦ ?_
    have h0 : 0 ≤ wA d * wB d' := mul_nonneg (weight_nonneg hA d) (weight_nonneg hB d')
    by_cases hw : wA d * wB d' = 0
    · rw [hw]; simp
    · have h1 : wA d ≠ 0 := left_ne_zero_of_mul hw
      have h2 : wB d' ≠ 0 := right_ne_zero_of_mul hw
      exact mul_le_mul_of_nonneg_left (hW _ _ (hne x hx d h1) (hne y hy d' h2)) h0
  have hdiff : ∑ d, ∑ d', wA d * wB d' * (v d - v d') =
      (∑ d, wA d * v d) - ∑ d, wB d * v d := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [e1, e2, sA, sB]
    ring
  rw [hdA, hdB, ← hdiff]
  linarith

/-- Changing one player's law moves every payoff by at most `W/2` times the
`ℓ¹` distance of the laws, provided the mass at "never" is unchanged. -/
lemma abs_dpay_update_sub_le (r : Finset (Fin n) → E n) {L : Laws n N} (hL : IsLaws L)
    {i : Fin n} {W : ℝ} (hW : ∀ S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) (hN : 0 < N)
    (j : Fin n) {a b : Fin (N + 1) → ℝ} (ha : ∑ x, a x = 1) (hb : ∑ x, b x = 1)
    (hlast : a (Fin.last N) = b (Fin.last N)) :
    |dpay r (update L j a) i - dpay r (update L j b) i| ≤ W / 2 * ∑ x, |a x - b x| := by
  set G : Fin (N + 1) → ℝ := fun x ↦ dpay r (update L j (point x)) i with hG
  have hda : dpay r (update L j a) i = ∑ x, a x * G x := by
    rw [dpay_update, Finset.sum_apply]; simp [G, smul_eq_mul]
  have hdb : dpay r (update L j b) i = ∑ x, b x * G x := by
    rw [dpay_update, Finset.sum_apply]; simp [G, smul_eq_mul]
  set P := univ.filter fun x : Fin (N + 1) ↦ x ≠ Fin.last N with hP
  have hPne : P.Nonempty := ⟨⟨0, by omega⟩, by simp [P, Fin.ext_iff]; omega⟩
  obtain ⟨y0, hy0, hmin⟩ := exists_min_image P G hPne
  have hy0' : y0 ≠ Fin.last N := (mem_filter.1 hy0).2
  set m := G y0 + W / 2
  have hsum : ∑ x, a x * G x - ∑ x, b x * G x = ∑ x, (a x - b x) * (G x - m) := by
    have h0 : ∑ x, (a x - b x) * m = 0 := by rw [← sum_mul, sum_sub_distrib, ha, hb]; ring
    have h1 : ∑ x, (a x - b x) * (G x - m) =
        ∑ x, a x * G x - ∑ x, b x * G x - ∑ x, (a x - b x) * m := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [h1, h0, sub_zero]
  rw [hda, hdb, hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  rw [abs_mul]
  by_cases hx : x = Fin.last N
  · subst hx; rw [hlast, sub_self, abs_zero]; simp
  · have h1 := hmin x (mem_filter.2 ⟨mem_univ x, hx⟩)
    have h2 := dpay_point_sub_le r hL hW j hx hy0'
    have h3 : |G x - m| ≤ W / 2 := by
      rw [abs_le]; constructor <;> simp only [m, G] at h1 h2 ⊢ <;> linarith
    rw [mul_comm (W / 2)]
    exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- Changing all laws, one player at a time. -/
lemma abs_dpay_sub_le (r : Finset (Fin n) → E n) {A B : Laws n N} (hA : IsLaws A)
    (hB : IsLaws B) (hlast : ∀ j, A j (Fin.last N) = B j (Fin.last N)) {i : Fin n} {W : ℝ}
    (hW : ∀ S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) (hN : 0 < N) :
    |dpay r A i - dpay r B i| ≤ W / 2 * ∑ j, ∑ x, |A j x - B j x| := by
  set mix : Finset (Fin n) → Laws n N := fun C j ↦ if j ∈ C then A j else B j with hmix
  have hmixL : ∀ C, IsLaws (mix C) := fun C j ↦ by
    by_cases h : j ∈ C
    · simp only [mix, if_pos h]; exact hA j
    · simp only [mix, if_neg h]; exact hB j
  have key : ∀ C : Finset (Fin n), |dpay r (mix C) i - dpay r B i| ≤
      W / 2 * ∑ j ∈ C, ∑ x, |A j x - B j x| := by
    intro C
    induction C using Finset.induction_on with
    | empty =>
      have : mix ∅ = B := by funext j x; simp [mix]
      rw [this]; simp
    | insert j C hj ih =>
      have e1 : mix (insert j C) = update (mix C) j (A j) := by
        funext l x
        by_cases hl : l = j
        · subst hl; simp [mix]
        · simp [mix, hl]
      have e2 : mix C = update (mix C) j (B j) := by
        refine (update_eq_self_iff.2 ?_).symm
        simp [mix, hj]
      have h1 := abs_dpay_update_sub_le r (hmixL C) hW hN j (hA j).2 (hB j).2 (hlast j)
      rw [← e1, ← e2] at h1
      rw [sum_insert hj, mul_add]
      calc |dpay r (mix (insert j C)) i - dpay r B i|
          ≤ |dpay r (mix (insert j C)) i - dpay r (mix C) i| + |dpay r (mix C) i - dpay r B i| :=
            abs_sub_le _ _ _
        _ ≤ _ := add_le_add h1 ih
  have : mix univ = A := by funext j x; simp [mix]
  have h := key univ
  rwa [this] at h

end Dates

/-! ### Repeating laws -/

/-- The repetition with period `c` of the conditional quit probabilities of
the laws `L`. -/
noncomputable def perOf (c : ℕ) (L : Laws n c) : Profile n := fun j t ↦ condSeq (L j) (t % c)

section perOf

variable {c : ℕ} {L : Laws n c}

lemma isProfile_perOf (hL : IsLaws L) : IsProfile (perOf c L) :=
  fun j _ ↦ condSeq_mem (hL j).1 _

lemma perOf_period (L : Laws n c) (i : Fin n) (t : ℕ) : perOf c L i (t + c) = perOf c L i t := by
  simp [perOf, Nat.add_mod_right]

lemma perOf_last (h0 : ∀ j, L j (Fin.last c) = 0) (hc : 0 < c) (j : Fin n) :
    perOf c L j (c - 1) = 1 := by
  simp only [perOf, Nat.mod_eq_of_lt (show c - 1 < c by omega)]
  exact condSeq_last (h0 j) hc

lemma lawsOf_perOf (hL : IsLaws L) (h0 : ∀ j, L j (Fin.last c) = 0) :
    lawsOf c (perOf c L) = L := by
  funext j
  simp only [lawsOf]
  rw [lawOf_congr (s' := condSeq (L j)) fun t ht ↦ by simp [perOf, Nat.mod_eq_of_lt ht]]
  exact lawOf_condSeq (hL j).1 (hL j).2 (h0 j)

/-- Payoffs of the repetition and of its deviations in the planned-date
model. -/
lemma payoff_perOf (r : Finset (Fin n) → E n) (hL : IsLaws L) (h0 : ∀ j, L j (Fin.last c) = 0)
    (hc : 0 < c) (hn : ∀ i : Fin n, ∃ j, j ≠ i) (i : Fin n) {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    payoff r (deviate (perOf c L) i τ) i = dpay r (update L i (lawOf c τ)) i ∧
      payoff r (perOf c L) i = dpay r L i := by
  have hv' : Sem.Valid (perOf c L) := isProfile_perOf hL
  obtain ⟨j, hj⟩ := hn i
  have hdv : Sem.Valid (update (perOf c L) i τ) := Sem.valid_update hv' hτ
  have hz : Sem.survTo (update (perOf c L) i τ) c = 0 :=
    survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega)
      (by rw [update_of_ne hj]; exact perOf_last h0 hc j)
  have hz' : Sem.survTo (perOf c L) c = 0 :=
    survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega) (perOf_last h0 hc j)
  constructor
  · rw [deviate, payoff_eq_sem, payoff_eq_dpay r hdv hz, lawsOf_update, lawsOf_perOf hL h0]
  · rw [payoff_eq_sem, payoff_eq_dpay r hv' hz', lawsOf_perOf hL h0]

/-- It suffices to test the `c` dates and "never" for each player. -/
theorem isEpsEq_perOf_iff (r : Finset (Fin n) → E n) (hL : IsLaws L)
    (h0 : ∀ j, L j (Fin.last c) = 0) (hc : 0 < c) (hn : ∀ i : Fin n, ∃ j, j ≠ i) {ε : ℝ} :
    IsEpsEq r ε (perOf c L) ↔
      ∀ i (D : Fin (c + 1)), dpay r (update L i (point D)) i ≤ dpay r L i + ε := by
  constructor
  · intro h i D
    have hτ := dateSeq_mem (N := c) D
    have := h i (dateSeq c D) hτ
    obtain ⟨e1, e2⟩ := payoff_perOf r hL h0 hc hn i hτ
    rwa [e1, e2, lawOf_dateSeq] at this
  · intro h i τ hτ
    obtain ⟨e1, e2⟩ := payoff_perOf r hL h0 hc hn i hτ
    rw [e1, e2]
    exact dpay_update_le r L i (isLaw_lawOf hτ).1 (isLaw_lawOf hτ).2 (h i)

end perOf

/-! ### The search -/

/-- The merged laws of a bounded `ε'`-equilibrium: no planned date for a
deviation gains more than `ε' + 2β`. -/
lemma merged_dev_le (r : Finset (Fin n) → E n) {β : ℝ} {ε' : ℝ}
    {σ : Profile n} (hσ : IsProfile σ) {T : ℕ} (hT : ∀ i, σ i T = 1) (heq : IsEpsEq r ε' σ)
    (hn : ∀ i : Fin n, ∃ j, j ≠ i)
    {c : ℕ} (φ : Fin (T + 1 + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (T + 1 + 1))
    (hpres : ∀ i, |dpay r (push φ (lawsOf (T + 1) σ)) i - dpay r (lawsOf (T + 1) σ) i| ≤ β)
    (hdev : ∀ i D, |dpay r (update (push φ (lawsOf (T + 1) σ)) i (point D)) i -
      dpay r (update (lawsOf (T + 1) σ) i (point (rep D))) i| ≤ β)
    (i : Fin n) (D : Fin (c + 1)) :
    dpay r (update (push φ (lawsOf (T + 1) σ)) i (point D)) i ≤
      dpay r (push φ (lawsOf (T + 1) σ)) i + (ε' + 2 * β) := by
  have hv : Sem.Valid σ := hσ
  obtain ⟨j, hj⟩ := hn i
  have h1 := (abs_le.1 (hdev i D)).2
  have h3 := (abs_le.1 (hpres i)).1
  have hτx := dateSeq_mem (N := T + 1) (rep D)
  have hd := heq i (dateSeq (T + 1) (rep D)) hτx
  have hzz : Sem.survTo (update σ i (dateSeq (T + 1) (rep D))) (T + 1) = 0 :=
    survTo_eq_zero_of_one (j := j) (t := T) (Nat.lt_succ_self T)
      (by rw [update_of_ne hj]; exact hT j)
  have hzσ : Sem.survTo σ (T + 1) = 0 :=
    survTo_eq_zero_of_one (j := j) (t := T) (Nat.lt_succ_self T) (hT j)
  rw [deviate, payoff_eq_sem, payoff_eq_sem, payoff_eq_dpay r (Sem.valid_update hv hτx) hzz,
    payoff_eq_dpay r hv hzσ, lawsOf_update, lawOf_dateSeq] at hd
  linarith

/-- Section 6, finite search, bounded case, for a merging constant `B`. -/
theorem finite_search_of (deg : ModTwoDegree n) (r : Finset (Fin n) → E n)
    (hpair : ∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i) {W B : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W)
    (hm : MergeWith r (fun k ↦ B * W / (2 * k))) {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : B * W / k < ε) {N : ℕ} (hN : 4 * n * k * W / (ε - B * W / k) < N) :
    ∃ c, 0 < c ∧ c ≤ k ∧ ∃ L : Laws n c, IsLaws L ∧ (∀ j, L j (Fin.last c) = 0) ∧
      (∀ j x, ∃ m : ℕ, L j x = m / N) ∧ IsEpsEq r ε (perOf c L) := by
  classical
  obtain ⟨i0, j0, hij0, hle⟩ := hpair
  have hn : ∀ i : Fin n, ∃ j, j ≠ i := fun i ↦
    if h : i = i0 then ⟨j0, h ▸ hij0⟩ else ⟨i0, Ne.symm h⟩
  set g := ε - B * W / k with hgdef
  have hg0 : 0 < g := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hW0 : 0 ≤ W := by
    have := hW i0 {i0} {i0} (singleton_ne_empty i0) (singleton_ne_empty i0); linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h ↦ (h ▸ i0).elim0
    exact_mod_cast this
  have hNr : (0 : ℝ) < N :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (by positivity) hW0) hg0.le) hN
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hNg : 4 * n * k * W < g * N := by
    have := (div_lt_iff₀ hg0).1 hN; linarith
  obtain ⟨σ, hσ, ⟨T, hT⟩, heq⟩ :=
    exists_eps_eq_bounded deg r ⟨i0, j0, hij0, hle⟩ (g / 4) (by linarith)
  have hv : Sem.Valid σ := hσ
  obtain ⟨c, hc0, hck, φ, rep, hlast, hpres, hdev⟩ :=
    hm hk (Nat.succ_pos T) (isLaws_lawsOf (N := T + 1) (σ := σ) hσ)
  have e2 : 2 * (B * W / (2 * k)) = B * W / k := by ring
  set L' := push φ (lawsOf (T + 1) σ) with hL'def
  have hL' : IsLaws L' := isLaws_push' (isLaws_lawsOf hv) φ
  have hsN : ∀ j, lawsOf (T + 1) σ j (Fin.last (T + 1)) = 0 := by
    intro j
    simp only [lawsOf, lawOf, Fin.val_last, lt_irrefl, if_false]
    exact prod_eq_zero (mem_range.2 (Nat.lt_succ_self T)) (by rw [hT j, sub_self])
  have hL'last : ∀ j, L' j (Fin.last c) = 0 := by
    intro j
    have hf : univ.filter (fun x ↦ φ x = Fin.last c) = {Fin.last (T + 1)} := by
      ext x; simp [hlast]
    simp only [L', push, hf, sum_singleton, hsN]
  have hdevL' := merged_dev_le r hσ hT heq hn φ rep hpres hdev
  -- Rounding.
  set z : Fin (c + 1) := ⟨c - 1, by omega⟩
  set Z := univ.filter fun x : Fin (c + 1) ↦ (x : ℕ) < c - 1
  have hz : z ∉ Z := by simp [Z, z]
  have hcard : Z.card ≤ c - 1 := by
    calc Z.card ≤ (range (c - 1)).card :=
          card_le_card_of_injOn (fun x ↦ (x : ℕ)) (fun x hx ↦ by simpa [Z] using hx)
            fun x _ y _ h ↦ Fin.ext h
      _ = c - 1 := card_range _
  have hout : ∀ x : Fin (c + 1), x ∉ Z → x ≠ z → x = Fin.last c := by
    intro x h1 h2
    simp only [Z, mem_filter, mem_univ, true_and, not_lt] at h1
    have h3 : (x : ℕ) ≠ c - 1 := fun h ↦ h2 (Fin.ext h)
    exact Fin.ext (by simp; omega)
  have hround : ∀ j, ∃ b : Fin (c + 1) → ℝ, (∀ x, 0 ≤ b x) ∧ ∑ x, b x = 1 ∧
      (∀ x, ∃ m : ℕ, b x = m / N) ∧ (∀ x, x ∉ Z → x ≠ z → b x = 0) ∧
      ∑ x, |b x - L' j x| ≤ 2 * Z.card / N := fun j ↦
    round_law (hL' j).1 (hL' j).2 hz (fun x h1 h2 ↦ by rw [hout x h1 h2]; exact hL'last j) hN0
  choose L hL0 hL1 hgrid hsupp hclose using hround
  have hL : IsLaws L := fun j ↦ ⟨hL0 j, hL1 j⟩
  have hlastZ : Fin.last c ∉ Z := by simp [Z]
  have hlastz : Fin.last c ≠ z := fun h ↦ by
    have := congrArg Fin.val h; simp [z] at this; omega
  have hLlast : ∀ j, L j (Fin.last c) = 0 := fun j ↦ hsupp j _ hlastZ hlastz
  -- The total change of the laws.
  set S := ∑ j, ∑ x, |L j x - L' j x| with hSdef
  have hS : S ≤ n * (2 * (c - 1 : ℕ) / N) := by
    calc S ≤ ∑ _j : Fin n, (2 * (c - 1 : ℕ) / N : ℝ) := sum_le_sum fun j _ ↦ by
          refine (hclose j).trans ?_
          gcongr
      _ = n * (2 * (c - 1 : ℕ) / N) := by simp
  have hWS : W * S < 3 * g / 4 := by
    have h1 : W * S ≤ W * (n * (2 * (c - 1 : ℕ) / N)) := mul_le_mul_of_nonneg_left hS hW0
    have hc1 : ((c - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show c - 1 ≤ k by omega)
    have h2 : W * (n * (2 * (c - 1 : ℕ) / N)) ≤ 2 * n * k * W / N := by
      rw [show W * (n * (2 * (c - 1 : ℕ) / N)) = 2 * n * W * (c - 1 : ℕ) / N by ring,
        show 2 * n * k * W / N = 2 * n * W * k / N by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc1 (mul_nonneg (by positivity) hW0)) hNr.le
    have h3 : 2 * n * k * W / N < g / 2 := by
      rw [div_lt_iff₀ hNr]; nlinarith
    linarith
  refine ⟨c, hc0, hck, L, hL, hLlast, hgrid, ?_⟩
  rw [isEpsEq_perOf_iff r hL hLlast hc0 hn]
  intro i D
  have hW' : ∀ S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W := hW i
  have hA := isLaws_update_point hL i D
  have hB := isLaws_update_point hL' i D
  have h1 := Dates.abs_dpay_sub_le r hA hB (fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp
    · simp [update_of_ne hj, hLlast j, hL'last j]) hW' hc0
  have hle1 : ∑ j, ∑ x, |update L i (point D) j x - update L' i (point D) j x| ≤ S := by
    refine sum_le_sum fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [update_self, sub_self, abs_zero, sum_const_zero]
      exact sum_nonneg fun x _ ↦ abs_nonneg _
    · simp only [update_of_ne hj]; exact le_rfl
  have h2 := Dates.abs_dpay_sub_le r hL hL' (fun j ↦ by rw [hLlast j, hL'last j]) hW' hc0
  have h3 := hdevL' i D
  rw [e2] at h3
  have hb1 := (abs_le.1 h1).2
  have hb2 := (abs_le.1 h2).1
  have hm : W / 2 * ∑ j, ∑ x, |update L i (point D) j x - update L' i (point D) j x| ≤
      W / 2 * S := mul_le_mul_of_nonneg_left hle1 (by positivity)
  linarith

/-- Section 6, finite search, bounded case, with the paper's constant
`B_n = 4 min(n, 4)`: for `N > 4nkW/g`, `g = ε - B_n W/k`, some repetition,
with period `c ≤ k`, of laws whose masses are multiples of `1/N` and which
put no mass at "never" is an `ε`-equilibrium. -/
theorem finite_search_Bn (deg : ModTwoDegree n) (r : Finset (Fin n) → E n)
    (hpair : ∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : bconst n * W / k < ε) {N : ℕ} (hN : 4 * n * k * W / (ε - bconst n * W / k) < N) :
    ∃ c, 0 < c ∧ c ≤ k ∧ ∃ L : Laws n c, IsLaws L ∧ (∀ j, L j (Fin.last c) = 0) ∧
      (∀ j x, ∃ m : ℕ, L j x = m / N) ∧ IsEpsEq r ε (perOf c L) :=
  finite_search_of deg r hpair hW (mergeWith_Bn r hW) hk hg hN

/-- Section 6, finite search, bounded case, with the constant `4n`. -/
theorem finite_search (deg : ModTwoDegree n) (r : Finset (Fin n) → E n)
    (hpair : ∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : 4 * n * W / k < ε) {N : ℕ} (hN : 4 * n * k * W / (ε - 4 * n * W / k) < N) :
    ∃ c, 0 < c ∧ c ≤ k ∧ ∃ L : Laws n c, IsLaws L ∧ (∀ j, L j (Fin.last c) = 0) ∧
      (∀ j x, ∃ m : ℕ, L j x = m / N) ∧ IsEpsEq r ε (perOf c L) :=
  finite_search_of deg r hpair hW (mergeWith_4n r hW) hk hg hN

end Sublevel
