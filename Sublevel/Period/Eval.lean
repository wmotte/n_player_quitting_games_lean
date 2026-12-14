import Sublevel.Game

/-!
# Evaluations by stage weights

Section 6.1 of `paper/n_player_periodic_equilibria.tex`. Player `i`
receives the stage payoff `r ∅ i` before absorption and `r S i` from the
absorbing date onwards. A sequence of nonnegative weights `θ` summing to one
evaluates the stream by its weighted mean. Dates start at `0`: the stage
payoff at date `t` is `r S` if the first quitters `S` stopped at some date
`s ≤ t`.

The `T`-stage average has weights `1/T` on dates `0, …, T - 1`; geometric
weights are `λ (1 - λ)^t`.
-/

namespace Sublevel

open Finset

variable {n : ℕ}

/-- Expected stage payoff vector at date `t`. -/
noncomputable def stagePay (r : Finset (Fin n) → E n) (σ : Profile n) (t : ℕ) : E n :=
  (∑ s ∈ range (t + 1), survTo σ s •
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob (rates σ s) S • r S)
    + survTo σ (t + 1) • r ∅

/-- Nonnegative weights summing to one. -/
def IsWeights (θ : ℕ → ℝ) : Prop := (∀ t, 0 ≤ θ t) ∧ HasSum θ 1

/-- The `θ`-weighted mean of the expected stage payoffs. -/
noncomputable def evalPay (r : Finset (Fin n) → E n) (θ : ℕ → ℝ) (σ : Profile n) : E n :=
  fun i ↦ ∑' t, θ t * stagePay r σ t i

/-- No unilateral behavioural deviation gains more than `ε` under the
evaluation `θ`. -/
def IsEpsEqEval (r : Finset (Fin n) → E n) (θ : ℕ → ℝ) (ε : ℝ) (σ : Profile n) : Prop :=
  ∀ i (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
    evalPay r θ (deviate σ i τ) i ≤ evalPay r θ σ i + ε

/-- The `T`-stage average. -/
noncomputable def avgWeights (T : ℕ) : ℕ → ℝ := fun t ↦ if t < T then 1 / T else 0

/-- Geometric weights with parameter `lam`. -/
noncomputable def geoWeights (lam : ℝ) : ℕ → ℝ := fun t ↦ lam * (1 - lam) ^ t

end Sublevel
