import Sublevel.Period.Periodic
import Sublevel.Period.Merge
import Sublevel.Period.Merge16

/-!
# The merging constant `B_n`

Theorem 1 of `paper/n_player_periodic_equilibria.tex` uses
`B_n = 4 min(n, 4)`. Section 4.2 merges at cost `2nW/k` per comparison
(`Dates.merge`), Section 4.3 at cost `8W/k` (`Dates.merge16`). Written as
`B W / (2k)`, the first gives `B = 4n` and the second `B = 16`; the smaller
of the two is `B_n`.
-/

namespace Sublevel.Periodic

open Finset Dates

variable {n : ℕ}

/-- The paper's constant `B_n = 4 min(n, 4)`. -/
noncomputable def bconst (n : ℕ) : ℝ := 4 * ((min n 4 : ℕ) : ℝ)

lemma bconst_le_four_mul (n : ℕ) : bconst n ≤ 4 * n := by
  unfold bconst
  have : ((min n 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left n 4
  linarith

lemma bconst_le_sixteen (n : ℕ) : bconst n ≤ 16 := by
  unfold bconst
  have : ((min n 4 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast min_le_right n 4
  linarith

lemma one_le_bconst {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bconst n := by
  unfold bconst
  have : (1 : ℝ) ≤ ((min n 4 : ℕ) : ℝ) := by exact_mod_cast le_min hn (by norm_num)
  linarith

lemma mergeWith_4n (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) :
    MergeWith r (fun k ↦ 4 * n * W / (2 * k)) := by
  intro k hk N hN L hL
  obtain ⟨c, hc0, hck, φ, rep, -, hlast, -, hpres, hdev⟩ := merge r hW hk hN hL
  have e : 2 * (n : ℝ) * W / k = 4 * n * W / (2 * k) := by ring
  exact ⟨c, hc0, hck, φ, rep, hlast, fun i ↦ (hpres i).trans_eq e,
    fun i D ↦ (hdev i D).trans_eq e⟩

lemma mergeWith_16 (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) :
    MergeWith r (fun k ↦ 16 * W / (2 * k)) := by
  intro k hk N hN L hL
  obtain ⟨c, hc0, hck, φ, rep, -, hlast, -, hpres, hdev⟩ := merge16 r hW hk hN hL
  have e : 8 * W / k = 16 * W / (2 * k) := by ring
  exact ⟨c, hc0, hck, φ, rep, hlast, fun i ↦ (hpres i).trans_eq e,
    fun i D ↦ (hdev i D).trans_eq e⟩

lemma mergeWith_Bn (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) :
    MergeWith r (fun k ↦ bconst n * W / (2 * k)) := by
  by_cases h : n ≤ 4
  · have e : bconst n = 4 * n := by simp [bconst, min_eq_left h]
    rw [e]
    exact mergeWith_4n r hW
  · have e : bconst n = 16 := by
      simp only [bconst, min_eq_right (show 4 ≤ n by omega)]
      norm_num
    rw [e]
    exact mergeWith_16 r hW

end Sublevel.Periodic
