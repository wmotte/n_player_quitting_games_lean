import Sublevel.Game

/-!
# An exact stationary equilibrium when one player quits alone

Subsection "When one player quits alone" of
`paper/n_player_periodic_equilibria.tex`. Suppose every player prefers
any opponent quitting alone to quitting alone itself: `r {i} i < r {j} i`
for `i ≠ j`. Then the game has an exact equilibrium in stationary strategies
with all quit probabilities below one.

Work in the normalized table `w = normTab r`, where solitary quitting pays
zero, every entry lies in `[-1, 1]` and `w {j} i > 0` for `i ≠ j`. If every
`w ∅ i ≥ 0`, perpetual waiting is an equilibrium: a deviation of `i` yields
`w ∅ i` times the probability that nobody ever quits. Otherwise pick `j`
with `w ∅ j < 0` and let only `j` quit, at a constant rate `u ∈ (0, 1)` with
`u ≤ w {j} i` for every `i ≠ j`. Everybody receives `w {j}`. A deviation of
`j` faces waiting opponents and earns a multiple of `w ∅ j < 0`. For
`i ≠ j` the supremal deviation payoff `Z` satisfies
`Z = max (u * w {i, j} i) (u * w {j} i + (1 - u) * Z)` by equation (1),
and `u * w {i, j} i ≤ u ≤ w {j} i`, which forces `Z ≤ w {j} i`.
-/

namespace Sublevel

open Finset Function Filter Topology Sublevel.Concrete

variable {n : ℕ}

/-- The normalized version of `exists_stationary_exact`. -/
lemma Sem.exists_stationary_norm {w : Finset (Fin n) → E n} (hb : ∀ S i, |w S i| ≤ 1)
    (hsolo : ∀ i, w {i} i = 0) (hpos : ∀ i j, j ≠ i → 0 < w {j} i) :
    ∃ σ : Fin n → ℕ → ℝ, Sem.Valid σ ∧ (∀ i t, σ i (t + 1) = σ i t) ∧ (∀ i t, σ i t < 1) ∧
      ∀ i (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
        Sem.payoff w (update σ i τ) i ≤ Sem.payoff w σ i := by
  have h0 : Sem.Valid (0 : Fin n → ℕ → ℝ) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  by_cases hA : ∀ i, 0 ≤ w ∅ i
  · -- Perpetual waiting.
    refine ⟨0, h0, fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun i τ hτ ↦ ?_⟩
    rw [Sem.payoff_wait_dev hsolo hτ, Sem.payoff_zero hsolo]
    exact mul_le_of_le_one_left (hA i) (Sem.survInf_le_one (Sem.valid_update h0 hτ))
  push Not at hA
  obtain ⟨j, hj⟩ := hA
  -- A constant rate `u ∈ (0, 1)` below every `w {j} i` with `i ≠ j`.
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      u ∈ Set.Ioi 0 ∧ u < 1 ∧ ∀ i, i ≠ j → u ≤ w {j} i := by
    refine eventually_mem_nhdsWithin.and
      ((Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)).and
        (eventually_all.2 fun i ↦ ?_))
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    · exact Eventually.filter_mono nhdsWithin_le_nhds
        ((eventually_lt_nhds (hpos i j (Ne.symm hij))).mono fun _ h _ ↦ h.le)
  obtain ⟨u, hu0, hu1, hu⟩ := hev.exists
  have hu0 : 0 < u := hu0
  have hp : IsRate (update (0 : E n) j u) := solo_isRate j hu0.le hu1.le
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin n → ℕ → ℝ, σ = fun k _ ↦ update (0 : E n) j u k := ⟨_, rfl⟩
  have hv : Sem.Valid σ := fun k t ↦ by rw [hσdef]; exact hp k
  have hc : Sem.cons (update (0 : E n) j u) σ = σ := by
    rw [hσdef]; funext k t; cases t <;> rfl
  -- Everybody receives `w {j}`.
  have hP : ∀ k, Sem.payoff w σ k = w {j} k := by
    intro k
    have e := Sem.payoff_cons w hp hv k
    rw [hc, out_solo] at e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have h1 : u * (Sem.payoff w σ k - w {j} k) = 0 := by linarith
    have h2 := (mul_eq_zero.1 h1).resolve_left hu0.ne'
    linarith
  refine ⟨σ, hv, fun k t ↦ by rw [hσdef], fun k t ↦ ?_, fun i τ hτ ↦ ?_⟩
  · rw [hσdef]
    by_cases hk : k = j
    · subst hk; simpa using hu1
    · simp [update_of_ne hk]
  rw [hP]
  by_cases hij : i = j
  · -- The quitter faces opponents who never quit.
    subst hij
    have e : update σ i τ = update (0 : Fin n → ℕ → ℝ) i τ := by
      funext k t
      by_cases hk : k = i
      · subst hk; simp
      · simp [update_of_ne hk, hσdef]
    rw [e, Sem.payoff_wait_dev hsolo hτ, hsolo]
    have := Sem.survInf_nonneg (Sem.valid_update h0 hτ (i := i))
    nlinarith
  · -- An opponent of the quitter: equation (1) for the supremal deviation payoff.
    have hZ := Sem.Zsup_cons hb hp hv i
    rw [hc, quitPay_solo_other w hsolo hij u, waitPay_solo_other w hij u] at hZ
    have hQ : u * w {i, j} i ≤ w {j} i := by
      have := (abs_le.1 (hb {i, j} i)).2
      nlinarith [hu i hij]
    have hZle : Sem.Zsup w σ i ≤ w {j} i := by
      rcases le_total (u * w {i, j} i) (u * w {j} i + (1 - u) * Sem.Zsup w σ i) with h | h
      · rw [max_eq_right h] at hZ
        have h1 : u * (Sem.Zsup w σ i - w {j} i) = 0 := by linarith
        have h2 := (mul_eq_zero.1 h1).resolve_left hu0.ne'
        linarith
      · rw [max_eq_left h] at hZ
        linarith
    exact (Sem.le_Zsup hb hv hτ).trans hZle

/-- If every player prefers any opponent quitting alone to quitting alone
itself, the game has an exact equilibrium in stationary strategies whose quit
probabilities stay below one. -/
theorem exists_stationary_exact (r : Finset (Fin n) → E n)
    (h : ∀ i j, j ≠ i → r {i} i < r {j} i) :
    ∃ σ : Profile n, IsProfile σ ∧ IsEpsEq r 0 σ ∧ (∀ i t, σ i (t + 1) = σ i t) ∧
      (∀ i t, σ i t < 1) := by
  have hb : ∀ S i, |Sem.normTab r S i| ≤ 1 := by
    intro S i
    rcases (Sem.scale_nonneg r).eq_or_lt with h0 | hM
    · simp [Sem.normTab, ← h0]
    · exact Sem.normTab_bound r hM S i
  have hpos : ∀ i j, j ≠ i → 0 < Sem.normTab r {j} i := fun i j hji ↦ by
    have hd : 0 < r {j} i - r {i} i := sub_pos.2 (h i j hji)
    exact div_pos hd (hd.trans_le ((le_abs_self _).trans (Sem.le_scale r {j} i)))
  obtain ⟨σ, hv, hst, hlt, hdev⟩ := Sem.exists_stationary_norm hb (Sem.normTab_solo r) hpos
  refine ⟨σ, hv, fun i τ hτ ↦ ?_, hst, hlt⟩
  rw [deviate, payoff_eq_sem, payoff_eq_sem, Sem.payoff_normTab r (Sem.valid_update hv hτ),
    Sem.payoff_normTab r hv, add_zero]
  have := mul_le_mul_of_nonneg_left (hdev i τ hτ) (Sem.scale_nonneg r)
  linarith

end Sublevel
