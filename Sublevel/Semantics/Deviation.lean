import Sublevel.Semantics.Series

/-!
# Supremal deviation payoffs and equation (1)

`Zsup r σ i` is the supremum of player `i`'s payoff over all unilateral
behavioural deviations `τ` from `σ`, and `pair r σ` the pair of prescribed
and supremal deviation payoffs. For a table in `[-1, 1]`, prepending one date
at rates `p` acts on `pair` exactly by `prepend r p` (`pair_cons`), the
paper's equation (1). The deviator chooses its own date-0 rate freely, so it
can wait at date 0 even when `p i = 1`.

Perpetual waiting by every player yields `r ∅` and deviation payoffs at most
`max 0 (r ∅ i)` when solitary quitting pays zero (`Zsup_zero_le`).
-/

namespace Sublevel.Sem

open Finset Function Sublevel.Concrete

variable {n : ℕ} (r : Finset (Fin n) → E n)

/-- Payoffs of player `i` over all behavioural deviations from `σ`. -/
def devSet (σ : Fin n → ℕ → ℝ) (i : Fin n) : Set ℝ :=
  {y | ∃ τ : ℕ → ℝ, (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) ∧ payoff r (update σ i τ) i = y}

/-- The supremal deviation payoff of player `i`. -/
noncomputable def Zsup (σ : Fin n → ℕ → ℝ) (i : Fin n) : ℝ := sSup (devSet r σ i)

/-- Prescribed payoffs and supremal deviation payoffs. -/
noncomputable def pair (σ : Fin n → ℕ → ℝ) : E n × E n := (payoff r σ, fun i ↦ Zsup r σ i)

variable {r} {σ : Fin n → ℕ → ℝ}

lemma valid_update (hσ : Valid σ) {i : Fin n} {τ : ℕ → ℝ} (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    Valid (update σ i τ) := by
  intro k t
  by_cases h : k = i
  · subst h; simpa using hτ t
  · simpa [update_of_ne h] using hσ k t

lemma devSet_nonempty (hσ : Valid σ) (i : Fin n) : (devSet r σ i).Nonempty :=
  ⟨payoff r σ i, σ i, fun t ↦ hσ i t, by rw [update_eq_self]⟩

lemma devSet_bdd (hb : ∀ S i, |r S i| ≤ 1) (hσ : Valid σ) (i : Fin n) :
    BddAbove (devSet r σ i) :=
  ⟨1, by
    rintro y ⟨τ, hτ, rfl⟩
    exact (abs_le.1 (abs_payoff_le r (valid_update hσ hτ) fun S ↦ hb S i)).2⟩

lemma le_Zsup (hb : ∀ S i, |r S i| ≤ 1) (hσ : Valid σ) {i : Fin n} {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) : payoff r (update σ i τ) i ≤ Zsup r σ i :=
  le_csSup (devSet_bdd hb hσ i) ⟨τ, hτ, rfl⟩

lemma payoff_le_Zsup (hb : ∀ S i, |r S i| ≤ 1) (hσ : Valid σ) (i : Fin n) :
    payoff r σ i ≤ Zsup r σ i := by
  have := le_Zsup hb hσ (i := i) (τ := σ i) fun t ↦ hσ i t
  rwa [update_eq_self] at this

lemma Zsup_le_one (hb : ∀ S i, |r S i| ≤ 1) (hσ : Valid σ) (i : Fin n) : Zsup r σ i ≤ 1 :=
  csSup_le (devSet_nonempty hσ i) fun _ ⟨_, hτ, h⟩ ↦
    h ▸ (abs_le.1 (abs_payoff_le r (valid_update hσ hτ) fun S ↦ hb S i)).2

lemma pair_bound (hb : ∀ S i, |r S i| ≤ 1) (hσ : Valid σ) (i : Fin n) :
    |(pair r σ).1 i| ≤ 1 ∧ |(pair r σ).2 i| ≤ 1 := by
  have h1 := abs_le.1 (abs_payoff_le r hσ fun S ↦ hb S i)
  refine ⟨abs_le.2 h1, abs_le.2 ⟨?_, Zsup_le_one hb hσ i⟩⟩
  exact h1.1.trans (payoff_le_Zsup hb hσ i)

/-! ### One prepended date -/

/-- A sequence with a prescribed first term. -/
def seqCons (x : ℝ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | t + 1 => τ t

lemma update_cons (p : E n) (σ : Fin n → ℕ → ℝ) (i : Fin n) (τ : ℕ → ℝ) :
    update (cons p σ) i τ = cons (update p i (τ 0)) (update σ i fun t ↦ τ (t + 1)) := by
  funext k t
  cases t with
  | zero =>
    by_cases h : k = i
    · subst h; simp [cons]
    · simp [cons, update_of_ne h]
  | succ t =>
    by_cases h : k = i
    · subst h; simp [cons]
    · simp [cons, update_of_ne h]

lemma quitPay_update_self (p : E n) (i : Fin n) (x : ℝ) :
    quitPay r (update p i x) i = quitPay r p i := by
  unfold quitPay; rw [update_idem]

lemma waitPay_update_self (p D : E n) (i : Fin n) (x : ℝ) :
    waitPay r (update p i x) D i = waitPay r p D i := by
  unfold waitPay; rw [update_idem]

lemma waitPay_eq (p D : E n) (i : Fin n) : waitPay r p D i = waitPay r p 0 i + Uc p i * D i := by
  have := waitPay_sub r p D 0 i
  simp only [Pi.zero_apply, sub_zero] at this
  linarith

/-- A deviation from `cons p σ`: its date-0 rate `x` and its continuation. -/
lemma dev_cons_payoff {p : E n} (hp : IsRate p) (hσ : Valid σ) {i : Fin n} {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    payoff r (update (cons p σ) i τ) i = τ 0 * quitPay r p i +
      (1 - τ 0) * (waitPay r p 0 i + Uc p i * payoff r (update σ i fun t ↦ τ (t + 1)) i) := by
  rw [update_cons, payoff_cons r (isRate_update hp i (hτ 0).1 (hτ 0).2)
    (valid_update hσ fun t ↦ hτ (t + 1)), out_coord, update_self, quitPay_update_self,
    waitPay_update_self, waitPay_eq]

lemma mem_devSet_cons {p : E n} (hp : IsRate p) (hσ : Valid σ) {i : Fin n} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {τ : ℕ → ℝ} (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    x * quitPay r p i + (1 - x) * (waitPay r p 0 i + Uc p i * payoff r (update σ i τ) i) ∈
      devSet r (cons p σ) i := by
  have hτ' : ∀ t, 0 ≤ seqCons x τ t ∧ seqCons x τ t ≤ 1 := fun t ↦ by
    cases t with
    | zero => exact ⟨hx0, hx1⟩
    | succ t => exact hτ t
  exact ⟨seqCons x τ, hτ', by rw [dev_cons_payoff hp hσ hτ']; rfl⟩

/-- Equation (1), second half. -/
lemma Zsup_cons (hb : ∀ S i, |r S i| ≤ 1) {p : E n} (hp : IsRate p) (hσ : Valid σ) (i : Fin n) :
    Zsup r (cons p σ) i = max (quitPay r p i) (waitPay r p (fun k ↦ Zsup r σ k) i) := by
  rw [waitPay_eq]
  set Q := quitPay r p i
  set A := waitPay r p 0 i
  set U := Uc p i
  have hU : 0 ≤ U := Uc_nonneg hp i
  have hbdd := devSet_bdd hb (valid_cons hp hσ) i
  apply le_antisymm
  · refine csSup_le (devSet_nonempty (valid_cons hp hσ) i) ?_
    rintro y ⟨τ, hτ, rfl⟩
    rw [dev_cons_payoff hp hσ hτ]
    have hy := le_Zsup hb hσ (i := i) fun t ↦ hτ (t + 1)
    have h1 : A + U * payoff r (update σ i fun t ↦ τ (t + 1)) i ≤ max Q (A + U * Zsup r σ i) := by
      linarith [mul_le_mul_of_nonneg_left hy hU, le_max_right Q (A + U * Zsup r σ i)]
    calc τ 0 * Q + (1 - τ 0) * (A + U * payoff r (update σ i fun t ↦ τ (t + 1)) i)
        ≤ τ 0 * max Q (A + U * Zsup r σ i) + (1 - τ 0) * max Q (A + U * Zsup r σ i) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hτ 0).1)
            (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hτ 0).2))
      _ = max Q (A + U * Zsup r σ i) := by ring
  · have hw : ∀ τ : ℕ → ℝ, (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
        A + U * payoff r (update σ i τ) i ≤ Zsup r (cons p σ) i := fun τ hτ ↦ by
      have := le_csSup hbdd (mem_devSet_cons hp hσ (i := i) le_rfl zero_le_one hτ)
      rw [zero_mul, zero_add, sub_zero, one_mul] at this
      exact this
    refine max_le ?_ ?_
    · have := le_csSup hbdd (mem_devSet_cons hp hσ (i := i) zero_le_one le_rfl
        (τ := σ i) fun t ↦ hσ i t)
      rw [sub_self, zero_mul, add_zero, one_mul] at this
      exact this
    · rcases hU.eq_or_lt with h0 | hpos
      · have := hw (σ i) fun t ↦ hσ i t
        rw [← h0, zero_mul, add_zero] at this ⊢
        exact this
      · have hZ : Zsup r σ i ≤ (Zsup r (cons p σ) i - A) / U := by
          refine csSup_le (devSet_nonempty hσ i) ?_
          rintro y ⟨τ, hτ, rfl⟩
          rw [le_div_iff₀ hpos]
          have := hw τ hτ
          linarith
        have := mul_le_mul_of_nonneg_left hZ hU
        rw [mul_div_cancel₀ _ hpos.ne'] at this
        linarith

/-- Equation (1): prepending one date acts on `pair` by `prepend`. -/
lemma pair_cons (hb : ∀ S i, |r S i| ≤ 1) {p : E n} (hp : IsRate p) (hσ : Valid σ) :
    pair r (cons p σ) = prepend r p (pair r σ) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [pair, prepend]
    rw [payoff_cons r hp hσ, out_coord]
  · simp only [pair, prepend]
    exact Zsup_cons hb hp hσ i

/-! ### Perpetual waiting -/

lemma rates_update_zero (i : Fin n) (τ : ℕ → ℝ) (t : ℕ) :
    rates (update (0 : Fin n → ℕ → ℝ) i τ) t = update (0 : E n) i (τ t) := by
  funext k
  by_cases h : k = i
  · subst h; simp [rates]
  · simp [rates, update_of_ne h]

lemma stop_solo (hsolo : ∀ i, r {i} i = 0) (i : Fin n) (x : ℝ) :
    stop r (update (0 : E n) i x) i = 0 := by
  rw [stop_eq_out, out_solo]
  simp [hsolo]

lemma payoff_wait_dev (hsolo : ∀ i, r {i} i = 0) {i : Fin n} {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    payoff r (update (0 : Fin n → ℕ → ℝ) i τ) i =
      survInf (update (0 : Fin n → ℕ → ℝ) i τ) * r ∅ i := by
  have h0 : Valid (0 : Fin n → ℕ → ℝ) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  rw [payoff_apply r (valid_update h0 hτ)]
  simp [rates_update_zero, stop_solo hsolo]

lemma payoff_zero (hsolo : ∀ i, r {i} i = 0) (i : Fin n) :
    payoff r (0 : Fin n → ℕ → ℝ) i = r ∅ i := by
  have h := payoff_wait_dev (r := r) hsolo (i := i) (τ := 0) fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hu : update (0 : Fin n → ℕ → ℝ) i 0 = 0 := update_eq_self_iff.2 rfl
  have hs : survInf (0 : Fin n → ℕ → ℝ) = 1 := by
    simp [survInf, survTo]
  rw [hu, hs, one_mul] at h
  exact h

/-- Against perpetual waiting, no deviation pays more than `max 0 (r ∅ i)`. -/
lemma Zsup_zero_le (hsolo : ∀ i, r {i} i = 0) (i : Fin n) :
    Zsup r (0 : Fin n → ℕ → ℝ) i ≤ max 0 (r ∅ i) := by
  have h0 : Valid (0 : Fin n → ℕ → ℝ) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  refine csSup_le (devSet_nonempty h0 i) ?_
  rintro y ⟨τ, hτ, rfl⟩
  rw [payoff_wait_dev hsolo hτ]
  have hv := valid_update h0 hτ (i := i)
  have h1 := survInf_nonneg hv
  have h2 := survInf_le_one hv
  rcases le_total 0 (r ∅ i) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

end Sublevel.Sem
