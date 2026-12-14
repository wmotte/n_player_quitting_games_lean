import Sublevel.Period.Dates

/-!
# Merging dates into blocks

Section 4 of `paper/n_player_periodic_equilibria.tex`, subsections
"Which dates can we merge?" and "The cost of a new tie". A profile of
independent planned dates on `N` finite dates is replaced by its image under
a monotone map onto at most `k` blocks. Each block has a representative date
of maximal mass, and the mass of a block outside its representative is at
most `n / k`. Both the prescribed payoff and the payoff of a deviation to a
block (compared with a deviation to its representative) then move by at most
`2 * n * W / k`, where `W` bounds payoff differences between nonempty
coalitions.

The proof is a coupling: the image laws are the laws of `φ ∘ d`, the
first coalition changes only when some player draws a nonrepresentative date
in the first occupied block while another player occupies the same block,
and an independence argument bounds the probability of that event by
`2 * n / k`.
-/

namespace Sublevel.Dates

open Finset

variable {n N c : ℕ}

/-! ### Weights and the image laws -/

/-- The weight of a profile of dates under independent laws. -/
lemma weight_nonneg {L : Laws n N} (hL : IsLaws L) (d : Fin n → Fin (N + 1)) :
    0 ≤ ∏ j, L j (d j) :=
  prod_nonneg fun j _ ↦ (hL j).1 _

/-- The weights of all profiles sum to one. -/
lemma sum_weight {L : Laws n N} (hL : IsLaws L) :
    ∑ d : Fin n → Fin (N + 1), ∏ j, L j (d j) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun j _ ↦ (hL j).2

/-- Sums against the image laws are sums against the original laws of the
image profile `φ ∘ d`. -/
lemma sum_push (φ : Fin (N + 1) → Fin (c + 1)) (L : Laws n N)
    (F : (Fin n → Fin (c + 1)) → E n) :
    ∑ e : Fin n → Fin (c + 1), (∏ j, push φ L j (e j)) • F e =
      ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) • F (φ ∘ d) := by
  rw [← sum_fiberwise univ (fun d : Fin n → Fin (N + 1) ↦ φ ∘ d)]
  refine sum_congr rfl fun e _ ↦ ?_
  have hF : ∀ d ∈ univ.filter (fun d : Fin n → Fin (N + 1) ↦ φ ∘ d = e),
      (∏ j, L j (d j)) • F (φ ∘ d) = (∏ j, L j (d j)) • F e := by
    intro d hd
    rw [(mem_filter.1 hd).2]
  rw [sum_congr rfl hF, ← sum_smul]
  congr 1
  simp only [push]
  rw [prod_univ_sum]
  congr 1
  ext d
  simp [Fintype.mem_piFinset, funext_iff]

/-- The coupling identity: the payoff under the image laws is the expected
payoff of the first coalition of the image profile `φ ∘ d`. -/
lemma dpay_push (r : Finset (Fin n) → E n) (φ : Fin (N + 1) → Fin (c + 1)) (L : Laws n N) :
    dpay r (push φ L) = ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) • r (first (φ ∘ d)) :=
  sum_push φ L (fun e ↦ r (first e))

/-- The image of a point mass is the point mass at the image. -/
lemma push_point (φ : Fin (N + 1) → Fin (c + 1)) (x : Fin (N + 1)) :
    (fun y ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = y), point x x') = point (φ x) := by
  ext y
  simp only [point]
  simp only [sum_ite_eq', mem_filter, mem_univ, true_and]
  exact if_congr eq_comm rfl rfl

/-- Replacing a player's law by a point mass commutes with taking images. -/
lemma push_update_point (φ : Fin (N + 1) → Fin (c + 1)) (L : Laws n N) (i : Fin n)
    (x : Fin (N + 1)) :
    push φ (Function.update L i (point x)) = Function.update (push φ L) i (point (φ x)) := by
  ext j y
  by_cases h : j = i
  · subst h
    simp only [push, Function.update_self]
    exact congrFun (push_point φ x) y
  · simp [push, Function.update_of_ne h]

/-- A point-mass update of a family of laws is again a family of laws. -/
lemma isLaws_update_point {L : Laws n N} (hL : IsLaws L) (i : Fin n) (x : Fin (N + 1)) :
    IsLaws (Function.update L i (point x)) := by
  intro j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self, point]
    exact ⟨fun y ↦ by split_ifs <;> norm_num, by simp⟩
  · simpa [Function.update_of_ne h] using hL j

/-- Nobody quits first exactly when every date is "never". -/
lemma first_eq_empty_iff (d : Fin n → Fin (N + 1)) :
    first d = ∅ ↔ ∀ j, d j = Fin.last N := by
  constructor
  · intro h j
    by_contra hj
    obtain ⟨a, -, ha⟩ := exists_min_image univ d ⟨j, mem_univ j⟩
    have hlt : d a < Fin.last N :=
      lt_of_le_of_lt (ha j (mem_univ j)) (Fin.lt_last_iff_ne_last.2 hj)
    have : a ∈ first d := by
      simp only [first, mem_filter, mem_univ, true_and]
      exact ⟨hlt.ne, fun k ↦ ha k (mem_univ k)⟩
    simp [h] at this
  · intro h
    ext j
    simp [first, h]

/-! ### Independence -/

/-- Moving one coordinate within its fibre preserves sums of functions that do
not depend on that coordinate. -/
lemma sum_fibre_eq (j : Fin n) (G : (Fin n → Fin (N + 1)) → ℝ)
    (hG : ∀ d x, G (Function.update d j x) = G d) (x y : Fin (N + 1)) :
    ∑ d ∈ univ.filter (fun d : Fin n → Fin (N + 1) ↦ d j = x), G d =
      ∑ d ∈ univ.filter (fun d : Fin n → Fin (N + 1) ↦ d j = y), G d := by
  refine sum_nbij' (fun d ↦ Function.update d j y) (fun d ↦ Function.update d j x)
    ?_ ?_ ?_ ?_ ?_
  · intro d _; simp
  · intro d _; simp
  · intro d hd
    have hd' : d j = x := (mem_filter.1 hd).2
    simp only [Function.update_idem]
    rw [← hd', Function.update_eq_self]
  · intro d hd
    have hd' : d j = y := (mem_filter.1 hd).2
    simp only [Function.update_idem]
    rw [← hd', Function.update_eq_self]
  · intro d _
    exact (hG d y).symm

/-- Independence of one player's date from any statistic that ignores it. If
`g` does not depend on coordinate `j`, the expectation of `f (d j) * g d`
factors. The total mass of `L j` appears on the left so that no hypothesis on
the laws is needed. -/
lemma sum_indep (L : Laws n N) (j : Fin n) (f : Fin (N + 1) → ℝ)
    (g : (Fin n → Fin (N + 1)) → ℝ) (hg : ∀ d x, g (Function.update d j x) = g d) :
    (∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) * (f (d j) * g d)) * ∑ x, L j x =
      (∑ x, L j x * f x) * ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) * g d := by
  set w' : (Fin n → Fin (N + 1)) → ℝ := fun d ↦ ∏ k ∈ univ.erase j, L k (d k) with hw'
  have hsplit : ∀ d : Fin n → Fin (N + 1), ∏ k, L k (d k) = L j (d j) * w' d := fun d ↦
    (mul_prod_erase univ (fun k ↦ L k (d k)) (mem_univ j)).symm
  have hw'u : ∀ d x, w' (Function.update d j x) = w' d := by
    intro d x
    refine prod_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  set C : ℝ := ∑ d ∈ univ.filter (fun d : Fin n → Fin (N + 1) ↦ d j = 0), w' d * g d
  have key : ∀ F : Fin (N + 1) → ℝ,
      ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) * (F (d j) * g d) =
        (∑ x, L j x * F x) * C := by
    intro F
    rw [← sum_fiberwise univ (fun d : Fin n → Fin (N + 1) ↦ d j), sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    have h1 : ∀ d ∈ univ.filter (fun d : Fin n → Fin (N + 1) ↦ d j = x),
        (∏ k, L k (d k)) * (F (d j) * g d) = (L j x * F x) * (w' d * g d) := by
      intro d hd
      rw [hsplit, (mem_filter.1 hd).2]
      ring
    rw [sum_congr rfl h1, ← mul_sum,
      sum_fibre_eq j (fun d ↦ w' d * g d) (fun d z ↦ by simp only [hw'u, hg]) x 0]
  have h1 := key f
  have h2 := key (fun _ ↦ 1)
  simp only [one_mul, mul_one] at h2
  rw [h1, h2]
  ring

/-! ### The cost of a new tie -/

/-- The first block occupied by a player other than `j` under `φ ∘ d`, or
`Fin.last c` if every other player draws "never". -/
def tmin (φ : Fin (N + 1) → Fin (c + 1)) (d : Fin n → Fin (N + 1)) (j : Fin n) : Fin (c + 1) :=
  (univ.erase j).inf fun k ↦ φ (d k)

/-- The first block occupied by the others does not depend on one's own date. -/
lemma tmin_update (φ : Fin (N + 1) → Fin (c + 1)) (d : Fin n → Fin (N + 1)) (j : Fin n)
    (x : Fin (N + 1)) : tmin φ (Function.update d j x) j = tmin φ d j := by
  unfold tmin
  refine inf_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-- If merging changes the first coalition, some player `j` draws a date other
than the representative of its block, and that block is also the first block
occupied by the other players. -/
lemma exists_split_of_first_ne {φ : Fin (N + 1) → Fin (c + 1)} (rep : Fin (c + 1) → Fin (N + 1))
    (hmono : Monotone φ) (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N)
    {d : Fin n → Fin (N + 1)} (hd : first (φ ∘ d) ≠ first d) :
    ∃ j, d j ≠ rep (φ (d j)) ∧ tmin φ d j = φ (d j) := by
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
  have hge : ∀ j, φ (d p) ≤ tmin φ d j := fun j ↦ Finset.le_inf fun k _ ↦ hp.2 k
  have hpq : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hq
  by_cases hpr : d p = rep (φ (d p))
  · refine ⟨q, ?_, ?_⟩
    · rw [hB]
      intro h
      exact hq.ne (h.trans hpr.symm)
    · rw [hB]
      refine le_antisymm ?_ (hge q)
      exact inf_le (f := fun k ↦ φ (d k)) (mem_erase.2 ⟨hpq, mem_univ p⟩)
  · refine ⟨p, hpr, le_antisymm ?_ (hge p)⟩
    exact (inf_le (f := fun k ↦ φ (d k)) (mem_erase.2 ⟨hpq.symm, mem_univ q⟩)).trans_eq hB

/-- On a single profile, the first blocks occupied by the others take at most
two values: for every `j` other than a player `a` with the earliest block,
the value is the block of `a`. -/
lemma card_tmin_le (φ : Fin (N + 1) → Fin (c + 1)) (d : Fin n → Fin (N + 1)) :
    (univ.filter fun B : Fin (c + 1) ↦ ∃ j, tmin φ d j = B).card ≤ 2 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  · obtain ⟨a, -, ha⟩ := exists_min_image univ (fun k ↦ φ (d k)) univ_nonempty
    calc _ ≤ ({φ (d a), tmin φ d a} : Finset (Fin (c + 1))).card := by
          refine card_le_card fun B hB ↦ ?_
          obtain ⟨j, rfl⟩ := (mem_filter.1 hB).2
          by_cases hj : j = a
          · subst hj; simp
          · have : tmin φ d j = φ (d a) :=
              le_antisymm (inf_le (f := fun k ↦ φ (d k)) (mem_erase.2 ⟨Ne.symm hj, mem_univ a⟩))
                (Finset.le_inf fun k _ ↦ ha k (mem_univ k))
            simp [this]
      _ ≤ 2 := card_le_two

/-- The probability that merging by `φ` changes the first coalition is at most
`2 * ρ`, provided the nonrepresentative mass of every block is at most `ρ`. -/
lemma prob_change_le {φ : Fin (N + 1) → Fin (c + 1)} {rep : Fin (c + 1) → Fin (N + 1)}
    (hmono : Monotone φ) (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N)
    {L : Laws n N} (hL : IsLaws L) {ρ : ℝ}
    (hb : ∀ B, ∑ j, ∑ x, L j x * (if φ x = B ∧ x ≠ rep B then 1 else 0) ≤ ρ) :
    ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) * (if first (φ ∘ d) ≠ first d then 1 else 0)
      ≤ 2 * ρ := by
  set b : Fin n → Fin (c + 1) → ℝ :=
    fun j B ↦ ∑ x, L j x * (if φ x = B ∧ x ≠ rep B then 1 else 0) with hbdef
  have hb0 : ∀ j B, 0 ≤ b j B := fun j B ↦
    sum_nonneg fun x _ ↦ mul_nonneg ((hL j).1 x) (ite_nonneg zero_le_one le_rfl)
  have hρ : 0 ≤ ρ := (sum_nonneg fun j _ ↦ hb0 j 0).trans (hb 0)
  have step1 : ∀ d : Fin n → Fin (N + 1), (if first (φ ∘ d) ≠ first d then (1 : ℝ) else 0) ≤
      ∑ j, ∑ B, (if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) *
        (if tmin φ d j = B then 1 else 0) := by
    intro d
    have hnn : ∀ j B, 0 ≤ (if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) *
        (if tmin φ d j = B then 1 else 0) := fun j B ↦
      mul_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)
    split_ifs with h
    · obtain ⟨j, hj1, hj2⟩ := exists_split_of_first_ne rep hmono hlast h
      calc (1 : ℝ) = (if φ (d j) = φ (d j) ∧ d j ≠ rep (φ (d j)) then (1 : ℝ) else 0) *
            (if tmin φ d j = φ (d j) then 1 else 0) := by simp [hj1, hj2]
        _ ≤ ∑ B, (if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) *
            (if tmin φ d j = B then 1 else 0) :=
          single_le_sum (f := fun B ↦ (if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) *
            (if tmin φ d j = B then 1 else 0)) (fun B _ ↦ hnn j B) (mem_univ (φ (d j)))
        _ ≤ _ := single_le_sum (f := fun j ↦ ∑ B, (if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) *
            (if tmin φ d j = B then 1 else 0)) (fun j _ ↦ sum_nonneg fun B _ ↦ hnn j B) (mem_univ j)
    · exact sum_nonneg fun j _ ↦ sum_nonneg fun B _ ↦ hnn j B
  have step3 : ∀ j B, ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) *
      ((if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) * (if tmin φ d j = B then 1 else 0)) =
      b j B * ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) * (if tmin φ d j = B then 1 else 0) := by
    intro j B
    have h := sum_indep L j (fun x ↦ if φ x = B ∧ x ≠ rep B then (1 : ℝ) else 0)
      (fun d ↦ if tmin φ d j = B then (1 : ℝ) else 0) (fun d x ↦ by simp only [tmin_update])
    rw [(hL j).2, mul_one] at h
    exact h
  have step5 : ∀ d : Fin n → Fin (N + 1),
      ∑ j, ∑ B, b j B * (if tmin φ d j = B then (1 : ℝ) else 0) ≤ 2 * ρ := by
    intro d
    rw [sum_comm]
    calc _ ≤ ∑ B : Fin (c + 1), ρ * (if ∃ j, tmin φ d j = B then (1 : ℝ) else 0) := by
          refine sum_le_sum fun B _ ↦ ?_
          split_ifs with h
          · rw [mul_one]
            refine le_trans (sum_le_sum fun j _ ↦ ?_) (hb B)
            exact mul_le_of_le_one_right (hb0 j B) (by split_ifs <;> norm_num)
          · simp only [not_exists] at h
            simp [h]
      _ = ρ * ((univ.filter fun B : Fin (c + 1) ↦ ∃ j, tmin φ d j = B).card : ℝ) := by
          rw [← mul_sum, sum_boole]
      _ ≤ ρ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hρ
          exact_mod_cast card_tmin_le φ d
      _ = 2 * ρ := mul_comm _ _
  calc _ ≤ ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) *
        ∑ j, ∑ B, (if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) *
          (if tmin φ d j = B then 1 else 0) :=
        sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (step1 d) (weight_nonneg hL d)
    _ = ∑ j, ∑ B, ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) *
          ((if φ (d j) = B ∧ d j ≠ rep B then (1 : ℝ) else 0) * (if tmin φ d j = B then 1 else 0)) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
    _ = ∑ j, ∑ B, b j B * ∑ d : Fin n → Fin (N + 1),
          (∏ k, L k (d k)) * (if tmin φ d j = B then 1 else 0) := by
        simp only [step3]
    _ = ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) *
          ∑ j, ∑ B, b j B * (if tmin φ d j = B then (1 : ℝ) else 0) := by
        simp only [mul_sum]
        rw [eq_comm, sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun B _ ↦ sum_congr rfl fun d _ ↦ ?_
        ring
    _ ≤ ∑ d : Fin n → Fin (N + 1), (∏ k, L k (d k)) * (2 * ρ) :=
        sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (step5 d) (weight_nonneg hL d)
    _ = 2 * ρ := by rw [← sum_mul, sum_weight hL, one_mul]

/-- Merging by `φ` moves the expected payoff by at most `W` times the
probability that the first coalition changes. -/
lemma abs_dpay_push_sub_le (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W)
    {φ : Fin (N + 1) → Fin (c + 1)} (hlast : ∀ x, φ x = Fin.last c ↔ x = Fin.last N)
    {L : Laws n N} (hL : IsLaws L) (i : Fin n) :
    |dpay r (push φ L) i - dpay r L i| ≤
      W * ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) *
        (if first (φ ∘ d) ≠ first d then 1 else 0) := by
  have hdiff : dpay r (push φ L) i - dpay r L i = ∑ d : Fin n → Fin (N + 1),
      (∏ j, L j (d j)) * (r (first (φ ∘ d)) i - r (first d) i) := by
    rw [dpay_push]
    simp only [dpay, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib]
  rw [hdiff, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (weight_nonneg hL d), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hL d)
  have hiff : first (φ ∘ d) = ∅ ↔ first d = ∅ := by
    rw [first_eq_empty_iff, first_eq_empty_iff]
    simp only [Function.comp_apply, hlast]
  split_ifs with h
  · have h1 : first d ≠ ∅ := fun h1 ↦ h ((hiff.2 h1).trans h1.symm)
    have h2 : first (φ ∘ d) ≠ ∅ := fun h2 ↦ h1 (hiff.1 h2)
    rw [mul_one, abs_sub_le_iff]
    exact ⟨hW i _ _ h2 h1, hW i _ _ h1 h2⟩
  · rw [not_not] at h
    rw [h]
    simp

/-! ### Blocks of dates

The greedy construction runs over the finite dates `0, …, N - 1`, indexed by
natural numbers. A date joins the current block as long as the block mass
minus its largest date mass stays at most `ρ`. Otherwise it opens a new
block, and the closed block then has mass greater than `ρ`. -/

/-- Mass of block `B` among the first `N` dates, for the block map `f`. -/
def bmass (m : ℕ → ℝ) (f : ℕ → ℕ) (N B : ℕ) : ℝ :=
  ∑ t ∈ range N, if f t = B then m t else 0

/-- The invariant of the greedy construction on the first `N` dates: `c`
consecutive nonempty blocks given by the monotone map `f`, a representative
of maximal mass in each block, nonrepresentative mass at most `ρ` in every
block, and mass greater than `ρ` in every block except the last. -/
structure IsBlocks (m : ℕ → ℝ) (ρ : ℝ) (N c : ℕ) (f rep : ℕ → ℕ) : Prop where
  pos : 0 < c
  lt : ∀ t < N, f t < c
  mono : ∀ s t, s ≤ t → t < N → f s ≤ f t
  rep_lt : ∀ B < c, rep B < N
  f_rep : ∀ B < c, f (rep B) = B
  rest : ∀ B < c, bmass m f N B - m (rep B) ≤ ρ
  le_rep : ∀ B < c, ∀ t < N, f t = B → m t ≤ m (rep B)
  heavy : ∀ B, B + 1 < c → ρ < bmass m f N B

lemma bmass_succ (m : ℕ → ℝ) {f f' : ℕ → ℕ} {N : ℕ} (h : ∀ t < N, f' t = f t) (B : ℕ) :
    bmass m f' (N + 1) B = bmass m f N B + if f' N = B then m N else 0 := by
  unfold bmass
  rw [sum_range_succ]
  congr 1
  exact sum_congr rfl fun t ht ↦ by rw [h t (mem_range.1 ht)]

/-- The greedy step that adds date `N` to the last block. -/
lemma IsBlocks.extend_same {m : ℕ → ℝ} {ρ : ℝ} {N c : ℕ} {f rep : ℕ → ℕ}
    (hb : IsBlocks m ρ N c f rep)
    (h : bmass m f N (c - 1) + m N - max (m (rep (c - 1))) (m N) ≤ ρ) :
    IsBlocks m ρ (N + 1) c (fun t ↦ if t < N then f t else c - 1)
      (fun B ↦ if B = c - 1 ∧ m (rep (c - 1)) < m N then N else rep B) := by
  have hc := hb.pos
  have hbm : ∀ B, bmass m (fun t ↦ if t < N then f t else c - 1) (N + 1) B =
      bmass m f N B + (if c - 1 = B then m N else 0) := by
    intro B
    rw [bmass_succ m (fun t ht ↦ if_pos ht)]
    simp
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    by_cases hc' : B = c - 1 ∧ m (rep (c - 1)) < m N
    · simp only [if_pos hc']; omega
    · simp only [if_neg hc']; omega
  · intro B hB
    by_cases hc' : B = c - 1 ∧ m (rep (c - 1)) < m N
    · simp only [if_pos hc', lt_irrefl, if_false]; exact hc'.1.symm
    · have h1 := hb.rep_lt B hB
      simp only [if_neg hc', if_pos h1]
      exact hb.f_rep B hB
  · intro B hB
    rw [hbm]
    by_cases hB0 : B = c - 1
    · subst hB0
      by_cases hMa : m (rep (c - 1)) < m N
      · simp only [hMa, and_self, if_true]
        rw [max_eq_right hMa.le] at h
        linarith
      · simp only [hMa, and_false, if_false, if_true]
        rw [max_eq_left (not_lt.1 hMa)] at h
        linarith
    · have h1 : c - 1 ≠ B := fun h ↦ hB0 h.symm
      simp only [h1, hB0, false_and, if_false, add_zero]
      exact hb.rest B hB
  · intro B hB t ht hft
    by_cases htN : t < N
    · simp only [if_pos htN] at hft
      have h1 := hb.le_rep B hB t htN hft
      by_cases hc' : B = c - 1 ∧ m (rep (c - 1)) < m N
      · simp only [if_pos hc']
        obtain ⟨rfl, hlt⟩ := hc'
        linarith
      · simp only [if_neg hc']
        exact h1
    · have htN' : t = N := by omega
      subst htN'
      simp only [lt_irrefl, if_false] at hft
      subst hft
      by_cases hMa : m (rep (c - 1)) < m t
      · simp [hMa]
      · simp only [hMa, and_false, if_false]
        exact (not_lt.1 hMa)
  · intro B hB
    rw [hbm]
    have h1 : c - 1 ≠ B := by omega
    simp only [h1, if_false, add_zero]
    exact hb.heavy B hB

/-- The greedy step that opens a new block at date `N`. -/
lemma IsBlocks.extend_new {m : ℕ → ℝ} {ρ : ℝ} {N c : ℕ} {f rep : ℕ → ℕ}
    (hb : IsBlocks m ρ N c f rep) (hρ : 0 ≤ ρ)
    (h : ρ < bmass m f N (c - 1) + m N - max (m (rep (c - 1))) (m N)) :
    IsBlocks m ρ (N + 1) (c + 1) (fun t ↦ if t < N then f t else c)
      (fun B ↦ if B = c then N else rep B) := by
  have hc := hb.pos
  have hbm : ∀ B, bmass m (fun t ↦ if t < N then f t else c) (N + 1) B =
      bmass m f N B + (if c = B then m N else 0) := by
    intro B
    rw [bmass_succ m (fun t ht ↦ if_pos ht)]
    simp
  have hzero : bmass m f N c = 0 :=
    sum_eq_zero fun t ht ↦ if_neg (ne_of_lt (hb.lt t (mem_range.1 ht)))
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [hbm]
    by_cases hBc : B = c
    · subst hBc
      simp only [if_true, hzero]
      linarith
    · have hB' : B < c := by omega
      have h1 : c ≠ B := fun h ↦ hBc h.symm
      simp only [h1, hBc, if_false, add_zero]
      exact hb.rest B hB'
  · intro B hB t ht hft
    by_cases hBc : B = c
    · subst hBc
      by_cases htN : t < N
      · simp only [if_pos htN] at hft
        exact absurd hft (ne_of_lt (hb.lt t htN))
      · have htN' : t = N := by omega
        subst htN'
        simp
    · have hB' : B < c := by omega
      by_cases htN : t < N
      · simp only [if_pos htN] at hft
        simp only [if_neg hBc]
        exact hb.le_rep B hB' t htN hft
      · simp only [if_neg htN] at hft
        exact absurd hft.symm hBc
  · intro B hB
    rw [hbm]
    have h1 : c ≠ B := by omega
    simp only [h1, if_false, add_zero]
    by_cases hB' : B + 1 < c
    · exact hb.heavy B hB'
    · have hB0 : B = c - 1 := by omega
      subst hB0
      have := le_max_right (m (rep (c - 1))) (m N)
      linarith

/-- The greedy construction exists for every positive number of finite dates. -/
lemma exists_isBlocks (m : ℕ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ {N : ℕ}, 0 < N → ∃ c f rep, IsBlocks m ρ N c f rep := by
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      refine ⟨1, fun _ ↦ 0, fun _ ↦ 0, one_pos, fun _ _ ↦ one_pos, fun _ _ _ _ ↦ le_rfl,
        fun _ _ ↦ one_pos, fun B hB ↦ by omega, ?_, ?_, fun B hB ↦ by omega⟩
      · intro B hB
        obtain rfl : B = 0 := by omega
        simp [bmass, hρ]
      · intro B hB t ht _
        obtain rfl : t = 0 := by omega
        exact le_rfl
    · obtain ⟨c, f, rep, hb⟩ := ih h0
      by_cases h : bmass m f N (c - 1) + m N - max (m (rep (c - 1))) (m N) ≤ ρ
      · exact ⟨_, _, _, hb.extend_same h⟩
      · exact ⟨_, _, _, hb.extend_new hρ (not_le.1 h)⟩

/-- The block map on planned dates: a finite date goes to its block, and
"never" goes to "never". -/
def blockMap (f : ℕ → ℕ) (hf : ∀ t < N, f t < c) : Fin (N + 1) → Fin (c + 1) :=
  fun x ↦ if h : (x : ℕ) < N then ⟨f x, Nat.lt_succ_of_lt (hf x h)⟩ else Fin.last c

lemma blockMap_val (f : ℕ → ℕ) (hf : ∀ t < N, f t < c) (x : Fin (N + 1)) :
    ((blockMap f hf x : Fin (c + 1)) : ℕ) = if (x : ℕ) < N then f x else c := by
  unfold blockMap
  split_ifs <;> simp

/-- The representative dates: a block goes to its representative, and "never"
goes to "never". -/
def repMap (rep : ℕ → ℕ) (hr : ∀ B < c, rep B < N) : Fin (c + 1) → Fin (N + 1) :=
  fun B ↦ if h : (B : ℕ) < c then ⟨rep B, Nat.lt_succ_of_lt (hr B h)⟩ else Fin.last N

lemma repMap_val (rep : ℕ → ℕ) (hr : ∀ B < c, rep B < N) (B : Fin (c + 1)) :
    ((repMap rep hr B : Fin (N + 1)) : ℕ) = if (B : ℕ) < c then rep B else N := by
  unfold repMap
  split_ifs <;> simp

/-- Blocks for a mass function on planned dates. Every block outside its
representative has mass at most `ρ`, and either there is one block or the
blocks before the last one carry more than `ρ` each. -/
lemma exists_blocks (M : Fin (N + 1) → ℝ) (hM : ∀ x, 0 ≤ M x) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hN : 0 < N) :
    ∃ c : ℕ, 0 < c ∧ (c = 1 ∨ ((c : ℝ) - 1) * ρ < ∑ x, M x) ∧
      ∃ (φ : Fin (N + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (N + 1)),
        Monotone φ ∧ (∀ x, φ x = Fin.last c ↔ x = Fin.last N) ∧ (∀ D, φ (rep D) = D) ∧
        ∀ B, ∑ x, M x * (if φ x = B ∧ x ≠ rep B then 1 else 0) ≤ ρ := by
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
  obtain ⟨c, f, rep, hb⟩ := exists_isBlocks m hρ hN
  refine ⟨c, hb.pos, ?_, blockMap f hb.lt, repMap rep hb.rep_lt, ?_, ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge c 2 with hc | hc
    · left
      have := hb.pos
      omega
    · right
      have hsplit : ∑ B ∈ range c, bmass m f N B = ∑ t ∈ range N, m t := by
        unfold bmass
        rw [sum_comm]
        refine sum_congr rfl fun t ht ↦ ?_
        rw [sum_ite_eq, if_pos (mem_range.2 (hb.lt t (mem_range.1 ht)))]
      have hbm0 : ∀ B, 0 ≤ bmass m f N B := fun B ↦
        sum_nonneg fun t _ ↦ ite_nonneg (hm0 t) le_rfl
      calc ((c : ℝ) - 1) * ρ = ∑ _B ∈ range (c - 1), ρ := by
            rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ c)]
            simp
        _ < ∑ B ∈ range (c - 1), bmass m f N B :=
            sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun B hB ↦
              hb.heavy B (by have := mem_range.1 hB; omega)
        _ ≤ ∑ B ∈ range c, bmass m f N B :=
            sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
              fun B _ _ ↦ hbm0 B
        _ = ∑ t ∈ range N, m t := hsplit
        _ ≤ ∑ t ∈ range (N + 1), m t := by
            rw [sum_range_succ]
            linarith [hm0 N]
        _ = _ := htot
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
  · intro x
    rw [Fin.ext_iff, Fin.ext_iff, blockMap_val, Fin.val_last, Fin.val_last]
    have hx := x.isLt
    split_ifs with h1
    · have := hb.lt _ h1
      constructor <;> intro h <;> omega
    · constructor <;> intro h <;> omega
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
    set R : ℕ := if (B : ℕ) < c then rep B else N with hR
    set g : ℕ → ℝ := fun t ↦ m t * (if t < N ∧ f t = B ∧ t ≠ R then 1 else 0) with hg
    have hcond : ∀ x : Fin (N + 1), (blockMap f hb.lt x = B ∧ x ≠ repMap rep hb.rep_lt B) ↔
        ((x : ℕ) < N ∧ f x = B ∧ (x : ℕ) ≠ R) := by
      intro x
      rw [Fin.ext_iff, blockMap_val, Ne, Fin.ext_iff, repMap_val]
      have hx := x.isLt
      have hB := B.isLt
      by_cases h1 : (x : ℕ) < N
      · rw [if_pos h1, ← hR]
        simp only [h1, true_and, ne_eq]
      · rw [if_neg h1, ← hR]
        constructor
        · rintro ⟨h2, h3⟩
          exfalso
          apply h3
          rw [hR, if_neg (by omega)]
          omega
        · rintro ⟨h2, -⟩
          exact absurd h2 h1
    have hsum : ∑ x, M x * (if blockMap f hb.lt x = B ∧ x ≠ repMap rep hb.rep_lt B then 1 else 0)
        = ∑ t ∈ range (N + 1), g t := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hg, ← hmM x]
      exact congrArg _ (if_congr (hcond x) rfl rfl)
    rw [hsum, sum_range_succ]
    have hgN : g N = 0 := by simp [g]
    rw [hgN, add_zero]
    by_cases h1 : (B : ℕ) < c
    · have hR' : R = rep B := by rw [hR, if_pos h1]
      have h2 := hb.rep_lt _ h1
      have key : ∀ t ∈ range N, (if f t = B then m t else 0) =
          g t + if rep B = t then m t else 0 := by
        intro t ht
        have htN := mem_range.1 ht
        by_cases h3 : t = rep B
        · subst h3
          simp [g, hR', hb.f_rep _ h1]
        · have h4 : rep B ≠ t := fun h ↦ h3 h.symm
          simp only [g, hR', htN, h3, h4, true_and, ne_eq, not_false_eq_true, and_true,
            if_false, add_zero]
          split_ifs <;> simp
      have hbm : bmass m f N B = ∑ t ∈ range N, g t + m (rep B) := by
        unfold bmass
        rw [sum_congr rfl key, sum_add_distrib, sum_ite_eq, if_pos (mem_range.2 h2)]
      have := hb.rest _ h1
      linarith
    · have hz : ∀ t ∈ range N, g t = 0 := by
        intro t ht
        have htN := mem_range.1 ht
        have : ¬ (t < N ∧ f t = B ∧ t ≠ R) := by
          rintro ⟨-, h5, -⟩
          have := hb.lt t htN
          omega
        simp [g, this]
      rw [sum_eq_zero hz]
      exact hρ

/-- Under the payoff bound `hW`, a change probability `P` with
`0 ≤ P ≤ 2 * (n / k)` costs at most `2 * n * W / k`. The bound forces
`W ≥ 0` when there is a player, and with no players both sides vanish. -/
lemma mul_le_of_prob_le (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {k : ℕ} {P : ℝ}
    (hP0 : 0 ≤ P) (hP : P ≤ 2 * ((n : ℝ) / k)) :
    W * P ≤ 2 * n * W / k := by
  rcases le_or_gt 0 W with hW0 | hW0
  · calc W * P ≤ W * (2 * ((n : ℝ) / k)) := mul_le_mul_of_nonneg_left hP hW0
      _ = 2 * n * W / k := by ring
  · have hn : n = 0 := by
      by_contra hn
      have j : Fin n := ⟨0, by omega⟩
      have := hW j {j} {j} (singleton_ne_empty j) (singleton_ne_empty j)
      rw [sub_self] at this
      linarith
    subst hn
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div]
    nlinarith

/-- **Merging dates.** For every `k > 0`, the planned dates of a profile can be
merged into `c ≤ k` consecutive blocks by a monotone map `φ` with
representatives `rep`, such that the prescribed payoff and the payoff of every
deviation to a block (compared with the deviation to its representative) move
by at most `2 * n * W / k`. -/
theorem merge (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W)
    {k : ℕ} (hk : 0 < k) {N : ℕ} (hN : 0 < N) {L : Laws n N} (hL : IsLaws L) :
    ∃ c, 0 < c ∧ c ≤ k ∧ ∃ (φ : Fin (N + 1) → Fin (c + 1)) (rep : Fin (c + 1) → Fin (N + 1)),
      Monotone φ ∧ (∀ x, φ x = Fin.last c ↔ x = Fin.last N) ∧ (∀ D, φ (rep D) = D) ∧
      (∀ i, |dpay r (push φ L) i - dpay r L i| ≤ 2 * n * W / k) ∧
      (∀ i D, |dpay r (Function.update (push φ L) i (point D)) i -
               dpay r (Function.update L i (point (rep D))) i| ≤ 2 * n * W / k) := by
  set M : Fin (N + 1) → ℝ := fun x ↦ ∑ j, L j x with hMdef
  have hM : ∀ x, 0 ≤ M x := fun x ↦ sum_nonneg fun j _ ↦ (hL j).1 x
  have hMsum : ∑ x, M x = n := by
    simp only [M]
    rw [sum_comm]
    simp [(hL _).2]
  set ρ : ℝ := (n : ℝ) / k with hρdef
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hρ : 0 ≤ ρ := by positivity
  have hkρ : (k : ℝ) * ρ = n := by
    rw [hρdef]
    field_simp
  obtain ⟨c, hc0, hcount, φ, rep, hmono, hlast, hrep, hblock⟩ := exists_blocks M hM hρ hN
  have hck : c ≤ k := by
    rcases hcount with h | h
    · omega
    · by_contra hlt
      have hk1 : (k : ℝ) + 1 ≤ c := by exact_mod_cast (show k + 1 ≤ c by omega)
      have : (k : ℝ) * ρ ≤ ((c : ℝ) - 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ
      linarith
  have hbL : ∀ B, ∑ j, ∑ x, L j x * (if φ x = B ∧ x ≠ rep B then 1 else 0) ≤ ρ := by
    intro B
    rw [sum_comm]
    simpa only [M, sum_mul] using hblock B
  have hP0 : ∀ L' : Laws n N, IsLaws L' → 0 ≤ ∑ d : Fin n → Fin (N + 1),
      (∏ j, L' j (d j)) * (if first (φ ∘ d) ≠ first d then 1 else 0) := fun L' hL' ↦
    sum_nonneg fun d _ ↦ mul_nonneg (weight_nonneg hL' d) (ite_nonneg zero_le_one le_rfl)
  refine ⟨c, hc0, hck, φ, rep, hmono, hlast, hrep, ?_, ?_⟩
  · intro i
    exact (abs_dpay_push_sub_le r hW hlast hL i).trans
      (mul_le_of_prob_le r hW (hP0 L hL) (prob_change_le hmono hlast hL hbL))
  · intro i D
    have hpush := push_update_point φ L i (rep D)
    rw [hrep] at hpush
    rw [← hpush]
    have hL' := isLaws_update_point hL i (rep D)
    have hbL' : ∀ B, ∑ j, ∑ x, Function.update L i (point (rep D)) j x *
        (if φ x = B ∧ x ≠ rep B then 1 else 0) ≤ ρ := by
      intro B
      refine le_trans (sum_le_sum fun j _ ↦ ?_) (hbL B)
      by_cases hj : j = i
      · subst hj
        have h0 : (if φ (rep D) = B ∧ rep D ≠ rep B then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]
          rintro ⟨h1, h2⟩
          rw [hrep] at h1
          exact h2 (h1 ▸ rfl)
        simp only [Function.update_self, point, ite_mul, one_mul, zero_mul, sum_ite_eq',
          mem_univ, if_true, h0]
        exact sum_nonneg fun x _ ↦ mul_nonneg ((hL j).1 x) (ite_nonneg zero_le_one le_rfl)
      · simp only [Function.update_of_ne hj, le_refl]
    exact (abs_dpay_push_sub_le r hW hlast hL' i).trans
      (mul_le_of_prob_le r hW (hP0 _ hL') (prob_change_le hmono hlast hL' hbL'))

end Sublevel.Dates
