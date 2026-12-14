import Sublevel.Main
import Sublevel.Semantics.Hull
import Sublevel.Semantics.Normalize

/-!
# The quitting game and the two conclusions

Dates are `0, 1, 2, …`. Before absorption the only history is joint
continuation, and a player's own past actions on that history are all
"continue". A behavioural strategy of player `i` is therefore a sequence
`σ i t ∈ [0, 1]` of quit probabilities, one for each date. At date `t` the
players quit independently, so the coalition `S` quits with probability
`prob (rates σ t) S` given survival to `t`. The first nonempty coalition
determines the payoff. If nobody ever quits, `r ∅` does.

`payoff r σ` is the expected payoff vector. A unilateral behavioural
deviation of `i` replaces `σ i` by any sequence `τ` in `[0, 1]`. Mixtures of
such sequences give convex combinations of payoffs and gain nothing more.

`exists_eps_eq` is the first conclusion of the paper's theorem and
`exists_eps_eq_bounded` the second. Both take a mod-2 degree on `ℝⁿ`, see
`Sublevel/Degree.lean`.
-/

namespace Sublevel

open Finset

variable {n : ℕ}

/-- A profile of behavioural strategies: quit probabilities by player and date. -/
abbrev Profile (n : ℕ) := Fin n → ℕ → ℝ

/-- Every quit probability lies in `[0, 1]`. -/
def IsProfile (σ : Profile n) : Prop := ∀ i t, 0 ≤ σ i t ∧ σ i t ≤ 1

/-- The rate vector of date `t`. -/
def rates (σ : Profile n) (t : ℕ) : E n := fun i ↦ σ i t

/-- Probability that nobody quits before date `t`. -/
def survTo (σ : Profile n) (t : ℕ) : ℝ :=
  ∏ s ∈ range t, ∏ i, (1 - σ i s)

/-- Probability that nobody ever quits. -/
noncomputable def survInf (σ : Profile n) : ℝ := ⨅ t, survTo σ t

/-- Expected payoff vector of the profile `σ`. -/
noncomputable def payoff (r : Finset (Fin n) → E n) (σ : Profile n) : E n :=
  (∑' t, survTo σ t •
      ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ S ≠ ∅), prob (rates σ t) S • r S)
    + survInf σ • r ∅

/-- Player `i` replaces its strategy by `τ`. -/
def deviate (σ : Profile n) (i : Fin n) (τ : ℕ → ℝ) : Profile n :=
  Function.update σ i τ

/-- No unilateral behavioural deviation gains more than `ε`. -/
def IsEpsEq (r : Finset (Fin n) → E n) (ε : ℝ) (σ : Profile n) : Prop :=
  ∀ i (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
    payoff r (deviate σ i τ) i ≤ payoff r σ i + ε

/-- Every player quits for sure at some common date: bounded private
stopping times. -/
def BoundedStop (σ : Profile n) : Prop := ∃ T, ∀ i, σ i T = 1

/-! ### Section 1 in the game

`Sublevel/Semantics/` repeats `rates`, `survTo`, `survInf` and `payoff`
verbatim, so the two copies agree by `rfl`. `eq_of_class` is the proof by
contradiction of Section 1: if no profile of a class closed under
prepending one date is an `ε`-equilibrium, the normalized table yields
`CoreData`, which `no_positive_minimum` refutes. -/

lemma payoff_eq_sem (r : Finset (Fin n) → E n) (σ : Profile n) :
    payoff r σ = Sem.payoff r σ := rfl

lemma eq_of_class (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {ε : ℝ} (hε : 0 < ε)
    (cls : Profile n → Prop) (hvalid : ∀ σ, cls σ → IsProfile σ)
    (hcons : ∀ p σ, IsRate p → cls σ → cls (Sem.cons p σ)) (hne : ∃ σ, cls σ)
    (hlow : (∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i) ∨ cls 0) :
    ∃ σ, cls σ ∧ IsEpsEq r ε σ := by
  by_contra hno
  push Not at hno
  rcases (Sem.scale_nonneg r).eq_or_lt with h0 | hM
  · obtain ⟨σ, hσ⟩ := hne
    refine hno σ hσ fun i τ hτ ↦ ?_
    have hv : Sem.Valid σ := hvalid σ hσ
    rw [deviate, payoff_eq_sem, payoff_eq_sem, Sem.payoff_normTab r (Sem.valid_update hv hτ),
      Sem.payoff_normTab r hv, ← h0, zero_mul, zero_mul]
    linarith
  · have hg : ∀ σ, cls σ → ∃ i, ε / Sem.scale r ≤
        Sem.Zsup (Sem.normTab r) σ i - Sem.payoff (Sem.normTab r) σ i := by
      intro σ hσ
      have h := hno σ hσ
      unfold IsEpsEq at h
      push Not at h
      obtain ⟨i, τ, hτ, hlt⟩ := h
      have hv : Sem.Valid σ := hvalid σ hσ
      have hZ := Sem.le_Zsup (Sem.normTab_bound r hM) hv hτ (i := i)
      rw [deviate, payoff_eq_sem, payoff_eq_sem, Sem.payoff_normTab r (Sem.valid_update hv hτ),
        Sem.payoff_normTab r hv] at hlt
      have : ε / Sem.scale r ≤ Sem.payoff (Sem.normTab r) (Function.update σ i τ) i -
          Sem.payoff (Sem.normTab r) σ i := by
        rw [div_le_iff₀ hM]; nlinarith
      exact ⟨i, by linarith⟩
    have hlow' : (∃ i j, j ≠ i ∧ Sem.normTab r {j} i ≤ 0) ∨ cls 0 :=
      hlow.imp (fun ⟨i, j, hji, hle⟩ ↦ ⟨i, j, hji, Sem.normTab_guard r hM hle⟩) id
    exact no_positive_minimum deg
      (Sem.coreData (Sem.normTab_bound r hM) hvalid hne (Sem.normTab_solo r) hcons
        (div_pos hε hM) hg hlow')

/-- First conclusion: every quitting game with real payoffs has an
independent behavioural `ε`-equilibrium for every `ε > 0`. -/
theorem exists_eps_eq (deg : ModTwoDegree n) (r : Finset (Fin n) → E n)
    (ε : ℝ) (hε : 0 < ε) : ∃ σ : Profile n, IsProfile σ ∧ IsEpsEq r ε σ :=
  eq_of_class deg r hε IsProfile (fun _ h ↦ h) (fun _ _ hp hσ ↦ Sem.valid_cons hp hσ)
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (Or.inr fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)

/-- Second conclusion: if `r_i({j}) ≤ r_i({i})` for some pair `i ≠ j`, bounded
private stopping times suffice. -/
theorem exists_eps_eq_bounded (deg : ModTwoDegree n) (r : Finset (Fin n) → E n)
    (hguard : ∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : Profile n, IsProfile σ ∧ BoundedStop σ ∧ IsEpsEq r ε σ := by
  obtain ⟨σ, ⟨hσ, hT⟩, h⟩ := eq_of_class deg r hε (fun σ ↦ IsProfile σ ∧ BoundedStop σ)
    (fun _ h ↦ h.1)
    (fun _ _ hp hσ ↦ ⟨Sem.valid_cons hp hσ.1, hσ.2.elim fun T hT ↦ ⟨T + 1, hT⟩⟩)
    ⟨fun _ _ ↦ 1, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, 0, fun _ ↦ rfl⟩ (Or.inl hguard)
  exact ⟨σ, hσ, hT, h⟩

end Sublevel
