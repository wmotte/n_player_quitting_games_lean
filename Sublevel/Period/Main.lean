import Sublevel.Period.MergeBn
import Sublevel.Period.Stationary

/-!
# Theorem 1 with the period bound `B_n W/ε`

`exists_periodic_Bn` is Theorem 1 of `paper/n_player_periodic_equilibria.tex`:
every quitting game has, for every `ε > 0`, an independent `ε`-equilibrium
of period at most `⌊B_n W/ε⌋ + 1`, `B_n = 4 min(n, 4)`, in which every date
is reached with positive probability. Here `W` is any bound on the range of
each player's payoffs over outcomes in which someone quits.
`exists_periodic` is the same statement with the constant `4n` of
Section 4.2 alone.

If no pair `i ≠ j` has `r_i({j}) ≤ r_i({i})`, the profile is the exact
stationary equilibrium of `exists_stationary_exact`. Otherwise
`exists_eps_eq_bounded` gives a bounded equilibrium, a merge
(`MergeWith`) shortens its calendar and `reachable_of` makes every date
reachable. `exists_periodic_of` does this for any merging constant `B`.
-/

namespace Sublevel

open Finset Dates Periodic

variable {n : ℕ}

/-- Theorem 1, period bound and reachability, for a merging constant `B`. -/
theorem exists_periodic_of (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {W B : ℝ}
    (hm : MergeWith r (fun k ↦ B * W / (2 * k))) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ IsEpsEq r ε σ ∧ 0 < ℓ ∧
      ℓ ≤ ⌊B * W / ε⌋₊ + 1 ∧ (∀ i t, σ i (t + ℓ) = σ i t) ∧ ∀ t, 0 < survTo σ t := by
  by_cases hpair : ∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i
  · obtain ⟨i0, j0, hij0, hle⟩ := hpair
    have hn : ∀ i : Fin n, ∃ j, j ≠ i := fun i ↦
      if h : i = i0 then ⟨j0, h ▸ hij0⟩ else ⟨i0, Ne.symm h⟩
    set k : ℕ := ⌊B * W / ε⌋₊ + 1 with hkdef
    have hk : 0 < k := Nat.succ_pos _
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hgap : B * W / k < ε := by
      have h1 : B * W / ε < k := by
        simpa [hkdef] using Nat.lt_floor_add_one (B * W / ε)
      rw [div_lt_iff₀ hkpos]
      rw [div_lt_iff₀ hε] at h1
      linarith
    set g := ε - B * W / k
    have hg : 0 < g := by linarith
    obtain ⟨σ, hσ, ⟨T, hT⟩, heq⟩ :=
      exists_eps_eq_bounded deg r ⟨i0, j0, hij0, hle⟩ (g / 3) (by linarith)
    obtain ⟨c, hc0, hck, φ, rep, hlast, hpres, hdev⟩ :=
      hm hk (Nat.succ_pos T) (isLaws_lawsOf (N := T + 1) (σ := σ) hσ)
    obtain ⟨σ', hσ', hper, hone, heq'⟩ :=
      periodic_of_merge r hσ hT heq hn hc0 φ rep hlast hpres hdev
    have e2 : 2 * (B * W / (2 * k)) = B * W / k := by ring
    obtain ⟨σ'', hσ'', hper'', hrange, heq''⟩ :=
      reachable_of r hc0 hσ' hper hone hn heq'
        (show g / 3 + 2 * (B * W / (2 * k)) < ε by rw [e2]; linarith)
    refine ⟨σ'', c, hσ'', heq'', hc0, hck, hper'', fun t ↦ ?_⟩
    exact prod_pos fun s _ ↦ prod_pos fun j _ ↦ by linarith [(hrange j s).2]
  · push Not at hpair
    obtain ⟨σ, hσ, heq, hper, hlt⟩ := exists_stationary_exact r hpair
    refine ⟨σ, 1, hσ, fun i τ hτ ↦ (heq i τ hτ).trans (by linarith), one_pos,
      Nat.le_add_left _ _, hper, fun t ↦ ?_⟩
    exact prod_pos fun s _ ↦ prod_pos fun j _ ↦ by linarith [hlt j s]

/-- Theorem 1, period bound and reachability (constant `4n`). -/
theorem exists_periodic (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ IsEpsEq r ε σ ∧ 0 < ℓ ∧
      ℓ ≤ ⌊4 * n * W / ε⌋₊ + 1 ∧ (∀ i t, σ i (t + ℓ) = σ i t) ∧ ∀ t, 0 < survTo σ t :=
  exists_periodic_of deg r (mergeWith_4n r hW) hε

/-- Theorem 1, period bound and reachability, with the paper's constant
`B_n = 4 min(n, 4)`. -/
theorem exists_periodic_Bn (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ IsEpsEq r ε σ ∧ 0 < ℓ ∧
      ℓ ≤ ⌊bconst n * W / ε⌋₊ + 1 ∧ (∀ i t, σ i (t + ℓ) = σ i t) ∧ ∀ t, 0 < survTo σ t :=
  exists_periodic_of deg r (mergeWith_Bn r hW) hε

/-- Theorem 2, upper bound: for payoffs in `[0, 1]` some `ε`-equilibrium has
period at most `⌊B_n/ε⌋ + 1`. -/
theorem period_upper (deg : ModTwoDegree n) (r : Finset (Fin n) → E n)
    (h01 : ∀ S i, 0 ≤ r S i ∧ r S i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ IsEpsEq r ε σ ∧ 0 < ℓ ∧
      ℓ ≤ ⌊bconst n / ε⌋₊ + 1 ∧ (∀ i t, σ i (t + ℓ) = σ i t) := by
  obtain ⟨σ, ℓ, h1, h2, h3, h4, h5, -⟩ := exists_periodic_Bn deg r (W := 1)
    (fun i S S' _ _ ↦ by linarith [(h01 S i).2, (h01 S' i).1]) hε
  exact ⟨σ, ℓ, h1, h2, h3, by simpa using h4, h5⟩

end Sublevel
