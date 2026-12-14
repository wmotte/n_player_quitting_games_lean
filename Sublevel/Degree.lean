import Mathlib

/-!
# The Brouwer degree modulo two, as an interface

Mathlib has no Brouwer degree. The proof uses four of its properties, listed
as properties 1–4 in Otte and Bar-Nir, *The singleton degree of four-player
quitting games*, V6, §3.1, p. 13, and in Deimling, *Nonlinear Functional
Analysis* (1985), Theorem 1.1 and Theorem 1.2. We record them as the fields
of a structure and prove every result for an arbitrary function satisfying
them. The Brouwer degree on `ℝⁿ`, reduced modulo two, is such a function.
That existence statement is the one fact this development does not verify.

A pair `(g, Ω)` is admissible when `Ω` is open and bounded, `g` is continuous
on `closure Ω` and has no zero on `frontier Ω`. Every field except `congr`
assumes or forces admissibility, and `congr` preserves it, so `deg` may take
any value on non-admissible pairs that depends only on `Ω` and on `g` on
`closure Ω`.
-/

namespace Sublevel

/-- Real `n`-space with the sup norm. -/
abbrev E (n : ℕ) := Fin n → ℝ

/-- Admissibility of a map on a set for the degree. -/
def Admissible {n : ℕ} (g : E n → E n) (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn g (closure Ω) ∧
    ∀ z ∈ frontier Ω, g z ≠ 0

/-- A degree modulo two on `ℝⁿ` with the four properties used in the proof. -/
structure ModTwoDegree (n : ℕ) where
  /-- The degree of `g` on `Ω`. -/
  deg : (E n → E n) → Set (E n) → ZMod 2
  /-- Property 1. A nonzero degree forces a zero in `Ω`. -/
  exists_zero : ∀ g Ω, Admissible g Ω → deg g Ω ≠ 0 → ∃ z ∈ Ω, g z = 0
  /-- Property 2. A translate of the identity has degree one at an interior
  point. -/
  normalization : ∀ (Ω : Set (E n)) (c : E n), IsOpen Ω →
    Bornology.IsBounded Ω → c ∈ Ω → deg (fun z ↦ z - c) Ω = 1
  /-- Property 3. Homotopy invariance with no zero on the frontier. -/
  homotopy : ∀ (H : ℝ → E n → E n) (Ω : Set (E n)), IsOpen Ω →
    Bornology.IsBounded Ω →
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ closure Ω) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier Ω, H t z ≠ 0) →
    deg (H 0) Ω = deg (H 1) Ω
  /-- Property 4. Additivity and excision. -/
  additivity : ∀ (g : E n → E n) (Ω Ω₁ Ω₂ : Set (E n)), IsOpen Ω →
    Bornology.IsBounded Ω → ContinuousOn g (closure Ω) →
    IsOpen Ω₁ → IsOpen Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω → Disjoint Ω₁ Ω₂ →
    (∀ z ∈ closure Ω, g z = 0 → z ∈ Ω₁ ∪ Ω₂) →
    deg g Ω = deg g Ω₁ + deg g Ω₂
  /-- The degree depends only on the values on `closure Ω`. -/
  congr : ∀ (g g' : E n → E n) (Ω : Set (E n)), Set.EqOn g g' (closure Ω) →
    deg g Ω = deg g' Ω

end Sublevel
