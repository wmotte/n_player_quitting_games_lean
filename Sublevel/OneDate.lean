import Sublevel.Degree

/-!
# The one-date game and the data that Section 1 delivers

`r S` is the normalized payoff vector when exactly the coalition `S` quits.
For quit rates `p` and a continuation vector `D`, `out r p D` is the expected
payoff vector of one date followed by `D` on joint continuation. Quitting for
sure and waiting for sure are obtained by updating one coordinate of `p`.

`CoreData` collects what Section 1 of the paper derives from the assumption
`μ > 0`: the compact closure `K` of attainable pairs (prescribed payoffs,
supremal deviation payoffs), closed under prepending one date (equation (1)),
the response floors `a`, the floor bound, inequality (2) and a low player.
The paper's Sections 2 and 3 show that such data cannot exist.
-/

namespace Sublevel

open Finset

variable {n : ℕ}

/-- Probability that exactly the coalition `S` quits at rates `p`. -/
def prob (p : E n) (S : Finset (Fin n)) : ℝ :=
  (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-- Expected payoff vector of one date at rates `p` with continuation `D`. -/
def out (r : Finset (Fin n) → E n) (p D : E n) : E n :=
  ∑ S : Finset (Fin n), prob p S • (if S = ∅ then D else r S)

/-- Player `i`'s payoff on quitting at this date. -/
def quitPay (r : Finset (Fin n) → E n) (p : E n) (i : Fin n) : ℝ :=
  out r (Function.update p i 1) 0 i

/-- Player `i`'s payoff on waiting at this date with continuation `D`. -/
def waitPay (r : Finset (Fin n) → E n) (p D : E n) (i : Fin n) : ℝ :=
  out r (Function.update p i 0) D i

/-- Rates in the unit cube. -/
def IsRate (p : E n) : Prop := ∀ i, 0 ≤ p i ∧ p i ≤ 1

/-- `p` is a Nash profile of the one-date game with continuation `D`. -/
def IsNash (r : Finset (Fin n) → E n) (D p : E n) : Prop :=
  IsRate p ∧ ∀ i, (0 < p i → waitPay r p D i ≤ quitPay r p i) ∧
    (p i < 1 → quitPay r p i ≤ waitPay r p D i)

/-- Prepending one date at rates `p` to a pair `(c, Z)`, equation (1). -/
def prepend (r : Finset (Fin n) → E n) (p : E n) (x : E n × E n) : E n × E n :=
  (fun i ↦ p i * quitPay r p i + (1 - p i) * waitPay r p x.1 i,
   fun i ↦ max (quitPay r p i) (waitPay r p x.2 i))

/-- The output of Section 1 under the hypothesis `μ > 0`. -/
structure CoreData (n : ℕ) where
  r : Finset (Fin n) → E n
  bound : ∀ S i, |r S i| ≤ 1
  solo : ∀ i, r {i} i = 0
  K : Set (E n × E n)
  K_compact : IsCompact K
  K_nonempty : K.Nonempty
  K_bound : ∀ x ∈ K, ∀ i, |x.1 i| ≤ 1 ∧ |x.2 i| ≤ 1
  K_prepend : ∀ x ∈ K, ∀ p, IsRate p → prepend r p x ∈ K
  μ : ℝ
  μ_pos : 0 < μ
  gap : ∀ x ∈ K, ∃ i, μ ≤ x.2 i - x.1 i
  a : E n
  floor_le : ∀ x ∈ K, ∀ i, a i ≤ x.2 i
  floor_attained : ∀ i, ∃ x ∈ K, x.2 i = a i
  floor_bound : ∀ i j, i ≠ j → a i ≤ max 0 (r {j} i)
  low_ineq : ∀ j, a j ≤ 0 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
    ∃ i, i ≠ j ∧ r {j} i < u * r {i, j} i
  low_exists : ∃ j, a j ≤ 0

end Sublevel
