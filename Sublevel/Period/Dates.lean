import Sublevel.Semantics.Series

/-!
# Planned dates

Section 1.1 and Section 4 of `paper/n_player_periodic_equilibria.tex`.
Each player's behavioural strategy induces a law for the planned date at
which it quits if nobody has quit earlier. Dates `0, …, N - 1` are finite
and `Fin.last N` stands for "never" (or "not before `N`"). With independent
planned dates the first quitters are the players with a finite minimal date.

This file holds the shared definitions. Lemmas about them live in the same
file (lead) and in `Merge.lean` (author B).
-/

namespace Sublevel.Dates

open Finset

variable {n N c : ℕ}

/-- A law for every player's planned date on `Fin (N + 1)`. -/
abbrev Laws (n N : ℕ) := Fin n → Fin (N + 1) → ℝ

/-- Every row is a probability vector. -/
def IsLaws (L : Laws n N) : Prop := ∀ j, (∀ x, 0 ≤ L j x) ∧ ∑ x, L j x = 1

/-- The first quitters for the planned dates `d`: players whose date is finite
and minimal. Empty if every date is `Fin.last N`. -/
def first (d : Fin n → Fin (N + 1)) : Finset (Fin n) :=
  univ.filter fun j ↦ d j ≠ Fin.last N ∧ ∀ k, d j ≤ d k

/-- Expected payoff vector under independent planned dates with laws `L`. -/
noncomputable def dpay (r : Finset (Fin n) → E n) (L : Laws n N) : E n :=
  ∑ d : Fin n → Fin (N + 1), (∏ j, L j (d j)) • r (first d)

/-- The point mass at `x`. -/
def point (x : Fin (N + 1)) : Fin (N + 1) → ℝ := fun y ↦ if y = x then 1 else 0

/-- The image laws under a map of dates. -/
def push (φ : Fin (N + 1) → Fin (c + 1)) (L : Laws n N) : Laws n c :=
  fun j y ↦ ∑ x ∈ univ.filter (fun x ↦ φ x = y), L j x

/-- The law of the planned date of a sequence `s` of quit probabilities, cut
at `N`: date `x < N` with probability `s x * ∏_{u<x} (1 - s u)`, and
`Fin.last N` with the remaining probability `∏_{u<N} (1 - s u)`. -/
def lawOf (N : ℕ) (s : ℕ → ℝ) : Fin (N + 1) → ℝ := fun x ↦
  if (x : ℕ) < N then s x * ∏ u ∈ range x, (1 - s u) else ∏ u ∈ range N, (1 - s u)

/-- The laws of a profile, cut at `N`. -/
def lawsOf (N : ℕ) (σ : Fin n → ℕ → ℝ) : Laws n N := fun j ↦ lawOf N (σ j)

end Sublevel.Dates
