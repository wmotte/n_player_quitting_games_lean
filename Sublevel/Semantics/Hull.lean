import Sublevel.Semantics.Deviation
import Sublevel.Semantics.Floor

/-!
# The hull `K` and the data of Section 1

For a normalized table `r` and a class `cls` of profiles that is closed
under prepending one date, `hull r cls` is the closure of the pairs
`pair r σ = (c, Z)` over the class. It is compact, lies in `[-1, 1]^{2n}`
and is closed under `prepend r p` (equation (1) and continuity). If at every
profile of the class some player gains at least `μ > 0` by a deviation, the
gap holds on the hull, the floors exist by compactness, and `coreData`
assembles the structure `CoreData n` that Sections 2 and 3 refute.

At least one player is low: under the row guard by the floor bound, and in
the unrestricted class through perpetual waiting.
-/

namespace Sublevel.Sem

open Finset Function Sublevel.Concrete

variable {n : ℕ} (r : Finset (Fin n) → E n) (cls : (Fin n → ℕ → ℝ) → Prop)

/-- The closure of attainable pairs over the class. -/
def hull : Set (E n × E n) := closure (pair r '' {σ | cls σ})

variable {r cls}
  (hb : ∀ S i, |r S i| ≤ 1) (hvalid : ∀ σ, cls σ → Valid σ)

include hb hvalid in
lemma hull_sub_ball : hull r cls ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  rintro _ ⟨σ, hσ, rfl⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun i ↦ by rw [Real.norm_eq_abs]; exact (pair_bound hb (hvalid σ hσ) i).1,
    fun i ↦ by rw [Real.norm_eq_abs]; exact (pair_bound hb (hvalid σ hσ) i).2⟩

include hb hvalid in
lemma hull_compact : IsCompact (hull r cls) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_closedBall.subset (hull_sub_ball hb hvalid))

include hb hvalid in
lemma hull_bound : ∀ x ∈ hull r cls, ∀ i, |x.1 i| ≤ 1 ∧ |x.2 i| ≤ 1 := by
  intro x hx i
  have h := mem_closedBall_zero_iff.1 (hull_sub_ball hb hvalid hx)
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(norm_le_pi_norm x.1 i).trans ((norm_fst_le x).trans h),
    (norm_le_pi_norm x.2 i).trans ((norm_snd_le x).trans h)⟩

lemma continuous_waitPay (r : Finset (Fin n) → E n) (p : E n) (i : Fin n) :
    Continuous fun D : E n ↦ waitPay r p D i := by
  have : (fun D : E n ↦ waitPay r p D i) = fun D ↦ waitPay r p 0 i + Uc p i * D i :=
    funext fun D ↦ waitPay_eq p D i
  rw [this]
  exact continuous_const.add (continuous_const.mul (continuous_apply i))

lemma continuous_prepend (r : Finset (Fin n) → E n) (p : E n) : Continuous (prepend r p) := by
  unfold prepend
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
  · exact continuous_const.add
      (continuous_const.mul ((continuous_waitPay r p i).comp continuous_fst))
  · exact continuous_const.max ((continuous_waitPay r p i).comp continuous_snd)

include hb hvalid in
lemma hull_prepend (hcons : ∀ p σ, IsRate p → cls σ → cls (cons p σ)) :
    ∀ x ∈ hull r cls, ∀ p, IsRate p → prepend r p x ∈ hull r cls := by
  intro x hx p hp
  refine map_mem_closure (continuous_prepend r p) hx ?_
  rintro _ ⟨σ, hσ, rfl⟩
  exact ⟨cons p σ, hcons p σ hp hσ, pair_cons hb hp (hvalid σ hσ)⟩

lemma hull_gap {μ : ℝ} (hg : ∀ σ, cls σ → ∃ i, μ ≤ Zsup r σ i - payoff r σ i) :
    ∀ x ∈ hull r cls, ∃ i, μ ≤ x.2 i - x.1 i := by
  intro x hx
  have hG : IsClosed {x : E n × E n | ∃ i, μ ≤ x.2 i - x.1 i} := by
    have : {x : E n × E n | ∃ i, μ ≤ x.2 i - x.1 i} = ⋃ i, {x | μ ≤ x.2 i - x.1 i} := by
      ext; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_le continuous_const
      (((continuous_apply i).comp continuous_snd).sub ((continuous_apply i).comp continuous_fst))
  refine closure_minimal ?_ hG hx
  rintro _ ⟨σ, hσ, rfl⟩
  exact hg σ hσ

lemma hull_nonempty (hne : ∃ σ, cls σ) : (hull r cls).Nonempty := by
  obtain ⟨σ, hσ⟩ := hne
  exact ⟨pair r σ, subset_closure ⟨σ, hσ, rfl⟩⟩

/-! ### Floors -/

variable (hne : ∃ σ, cls σ)

include hb hvalid hne in
lemma exists_floor (i : Fin n) : ∃ x ∈ hull r cls, IsMinOn (fun y : E n × E n ↦ y.2 i) (hull r cls) x :=
  (hull_compact hb hvalid).exists_isMinOn (hull_nonempty hne)
    ((continuous_apply i).comp continuous_snd).continuousOn

/-- The floors `a_i = min_K Z_i`. -/
noncomputable def floorVal (i : Fin n) : ℝ := (Classical.choose (exists_floor hb hvalid hne i)).2 i

lemma hull_floor_le : ∀ x ∈ hull r cls, ∀ i, floorVal hb hvalid hne i ≤ x.2 i := fun _ hx i ↦
  (Classical.choose_spec (exists_floor hb hvalid hne i)).2 hx

lemma hull_floor_attained : ∀ i, ∃ x ∈ hull r cls, x.2 i = floorVal hb hvalid hne i := fun i ↦
  ⟨_, (Classical.choose_spec (exists_floor hb hvalid hne i)).1, rfl⟩

/-! ### The data of Section 1 -/

variable (hsolo : ∀ i, r {i} i = 0) (hcons : ∀ p σ, IsRate p → cls σ → cls (cons p σ))
  {μ : ℝ} (hμ : 0 < μ) (hg : ∀ σ, cls σ → ∃ i, μ ≤ Zsup r σ i - payoff r σ i)

include hsolo hcons hμ hg in
lemma hull_low_exists (hlow : (∃ i j, j ≠ i ∧ r {j} i ≤ 0) ∨ cls 0) :
    ∃ j, floorVal hb hvalid hne j ≤ 0 := by
  rcases hlow with hguard | h0
  · obtain ⟨i, j, hji, hj⟩ := hguard
    refine ⟨i, ?_⟩
    have := floor_bound_of hb hsolo (hull_bound hb hvalid) (hull_prepend hb hvalid hcons)
      (hull_floor_le hb hvalid hne) (hull_floor_attained hb hvalid hne) i j hji.symm
    rwa [max_eq_left hj] at this
  · by_contra hcon
    push Not at hcon
    have hx : pair r 0 ∈ hull r cls := subset_closure ⟨0, h0, rfl⟩
    obtain ⟨i, hi⟩ := hull_gap hg _ hx
    have h1 := hull_floor_le hb hvalid hne _ hx i
    have h2 := Zsup_zero_le hsolo i (r := r)
    have h3 := payoff_zero hsolo i (r := r)
    have h4 := hcon i
    simp only [pair] at hi h1
    rw [h3] at hi
    rcases le_total (r ∅ i) 0 with h | h
    · rw [max_eq_left h] at h2; linarith
    · rw [max_eq_right h] at h2; linarith

/-- The output of Section 1. -/
noncomputable def coreData (hlow : (∃ i j, j ≠ i ∧ r {j} i ≤ 0) ∨ cls 0) : CoreData n where
  r := r
  bound := hb
  solo := hsolo
  K := hull r cls
  K_compact := hull_compact hb hvalid
  K_nonempty := hull_nonempty hne
  K_bound := hull_bound hb hvalid
  K_prepend := hull_prepend hb hvalid hcons
  μ := μ
  μ_pos := hμ
  gap := hull_gap hg
  a := floorVal hb hvalid hne
  floor_le := hull_floor_le hb hvalid hne
  floor_attained := hull_floor_attained hb hvalid hne
  floor_bound := floor_bound_of hb hsolo (hull_bound hb hvalid) (hull_prepend hb hvalid hcons)
    (hull_floor_le hb hvalid hne) (hull_floor_attained hb hvalid hne)
  low_ineq := low_ineq_of hb hsolo (hull_bound hb hvalid) (hull_prepend hb hvalid hcons) hμ
    (hull_gap hg) (hull_floor_attained hb hvalid hne)
  low_exists := hull_low_exists hb hvalid hne hsolo hcons hμ hg hlow

end Sublevel.Sem
