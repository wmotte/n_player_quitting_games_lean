import Sublevel.Concrete.Algebra
import Sublevel.Core

/-!
# The projected Nash map (Section 3, paragraph "Degree")

`clamp` is the coordinatewise projection `q` onto `[0,1]ⁿ`,
`fmap r D z = z - q(q z + Q(q z) - W(D, q z))` and `Ymap r D z = out r (q z) D`.
Roots are Nash profiles in the unit cube, Nash outputs dominate both pure
payoffs, the idle facts hold, and the total degree on `rateBox n` is one.
-/

namespace Sublevel.Concrete

open Set Filter Topology Function

variable {n : ℕ} (r : Finset (Fin n) → E n)

/-- Coordinatewise projection onto the unit cube. -/
def clamp (z : E n) : E n := fun i ↦ max 0 (min 1 (z i))

/-- Quitting minus waiting, coordinatewise. -/
def gainV (D p : E n) : E n := fun i ↦ quitPay r p i - waitPay r p D i

/-- The term inside the outer projection. -/
def inner (D z : E n) : E n := clamp z + gainV r D (clamp z)

/-- The projected Nash map. -/
def fmap (D z : E n) : E n := z - clamp (inner r D z)

/-- The output of a profile. -/
def Ymap (D z : E n) : E n := out r (clamp z) D

lemma continuous_clamp : Continuous (clamp : E n → E n) :=
  continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))

lemma clamp_isRate (z : E n) : IsRate (clamp z) := fun i ↦
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_of_isRate {z : E n} (hz : IsRate z) : clamp z = z := by
  funext i
  simp [clamp, min_eq_right (hz i).2, max_eq_right (hz i).1]

lemma clamp_zero : clamp (0 : E n) = 0 :=
  clamp_of_isRate fun _ ↦ ⟨le_rfl, zero_le_one⟩

lemma clamp_of_neg {x : E n} (hx : ∀ i, x i < 0) : clamp x = 0 := by
  funext i
  exact max_eq_left ((min_le_right _ _).trans (hx i).le)

lemma continuous_quitPay (i : Fin n) : Continuous fun p : E n ↦ quitPay r p i :=
  (continuous_apply i).comp
    ((continuous_out r).comp ((continuous_id.update i continuous_const).prodMk continuous_const))

lemma continuous_waitPay (i : Fin n) : Continuous fun x : E n × E n ↦ waitPay r x.1 x.2 i :=
  (continuous_apply i).comp
    ((continuous_out r).comp ((continuous_fst.update i continuous_const).prodMk continuous_snd))

lemma continuous_gainV : Continuous fun x : E n × E n ↦ gainV r x.1 x.2 := by
  refine continuous_pi fun i ↦ ?_
  have h1 : Continuous fun x : E n × E n ↦ quitPay r x.2 i :=
    (continuous_quitPay r i).comp continuous_snd
  have h2 := (continuous_waitPay r i).comp (continuous_snd.prodMk continuous_fst)
  have h3 := h1.sub h2
  exact h3

lemma continuous_inner : Continuous fun x : E n × E n ↦ inner r x.1 x.2 := by
  have h1 : Continuous fun x : E n × E n ↦ clamp x.2 := continuous_clamp.comp continuous_snd
  have h2 := (continuous_gainV r).comp (continuous_fst.prodMk h1)
  have h3 := h1.add h2
  exact h3

lemma continuous_fmap : Continuous (uncurry (fmap r)) := by
  have : uncurry (fmap r) = fun x : E n × E n ↦ x.2 - clamp (inner r x.1 x.2) := by
    funext x; rfl
  rw [this]
  exact continuous_snd.sub (continuous_clamp.comp (continuous_inner r))

lemma continuous_Ymap : Continuous (uncurry (Ymap r)) := by
  have h := (continuous_out r).comp ((continuous_clamp.comp continuous_snd).prodMk continuous_fst)
  exact h

/-! ### Roots -/

lemma root_isRate {D z : E n} (h : fmap r D z = 0) : IsRate z := by
  rw [sub_eq_zero.1 h]; exact clamp_isRate _

lemma root_isNash {D z : E n} (h : fmap r D z = 0) : IsNash r D z := by
  have hz := root_isRate r h
  have e := sub_eq_zero.1 h
  unfold inner at e
  rw [clamp_of_isRate hz] at e
  refine ⟨hz, fun i ↦ ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have ei := congrFun e i
    simp only [clamp, Pi.add_apply, gainV] at ei
    by_contra hc
    have : max 0 (min 1 (z i + (quitPay r z i - waitPay r z D i))) < z i :=
      max_lt hpos (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    linarith
  · have ei := congrFun e i
    simp only [clamp, Pi.add_apply, gainV] at ei
    by_contra hc
    have : z i < max 0 (min 1 (z i + (quitPay r z i - waitPay r z D i))) :=
      lt_max_of_lt_right (lt_min hlt (by linarith))
    linarith

lemma nash_quit_le {D p : E n} (h : IsNash r D p) (i : Fin n) :
    quitPay r p i ≤ out r p D i := by
  rw [out_coord]
  rcases lt_or_eq_of_le (h.1 i).2 with h1 | h1
  · have := (h.2 i).2 h1
    nlinarith [(h.1 i).1]
  · rw [h1]; linarith

lemma nash_wait_le {D p : E n} (h : IsNash r D p) (i : Fin n) :
    waitPay r p D i ≤ out r p D i := by
  rw [out_coord]
  rcases lt_or_eq_of_le (h.1 i).1 with h1 | h1
  · have := (h.2 i).1 h1
    nlinarith [(h.1 i).2]
  · rw [← h1]; linarith

/-! ### Idle -/

lemma Ymap_zero (D : E n) : Ymap r D 0 = D := by
  unfold Ymap
  rw [clamp_zero, out_zero]

lemma inner_zero (hsolo : ∀ i, r {i} i = 0) (D : E n) (i : Fin n) :
    inner r D 0 i = - D i := by
  unfold inner gainV
  rw [clamp_zero]
  simp [quitPay_zero, waitPay_zero, hsolo]

lemma idle_neg (hsolo : ∀ i, r {i} i = 0) (D : E n) (hD : ∃ i, D i < 0) : fmap r D 0 ≠ 0 := by
  obtain ⟨i, hi⟩ := hD
  intro h
  have := congrFun h i
  simp only [fmap, Pi.sub_apply, Pi.zero_apply, clamp, inner_zero r hsolo] at this
  have : 0 < max 0 (min 1 (-D i)) := lt_max_of_lt_right (lt_min zero_lt_one (by linarith))
  linarith

lemma idle_id (hsolo : ∀ i, r {i} i = 0) (D : E n) (hD : ∀ i, 0 < D i) :
    ∃ ρ > 0, ∀ᶠ D' in 𝓝 D, ∀ z : E n, ‖z‖ < ρ → fmap r D' z = z := by
  set O : Set (E n × E n) := {x | ∀ i, inner r x.1 x.2 i < 0} with hO
  have hOopen : IsOpen O := by
    rw [hO, setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuous_apply i).comp (continuous_inner r)) continuous_const
  have hmem : (D, (0 : E n)) ∈ O := fun i ↦ by
    simp only [inner_zero r hsolo]; linarith [hD i]
  have hN : O ∈ 𝓝 (D, (0 : E n)) := hOopen.mem_nhds hmem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hN
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ht₂
  refine ⟨ρ, hρ, Filter.mem_of_superset ht₁ fun D' hD' z hz ↦ ?_⟩
  have hz' : z ∈ t₂ := hball (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  have : (D', z) ∈ O := hsub (Set.mk_mem_prod hD' hz')
  simp only [fmap, clamp_of_neg this, sub_zero]

/-! ### Total degree -/

lemma isOpen_rateBox : IsOpen (rateBox n) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

lemma isBounded_rateBox : Bornology.IsBounded (rateBox n) :=
  (Metric.isBounded_Icc (fun _ : Fin n ↦ (-1 : ℝ)) (fun _ ↦ 2)).subset fun z hz ↦
    ⟨fun i ↦ (hz i (mem_univ i)).1.le, fun i ↦ (hz i (mem_univ i)).2.le⟩

lemma mem_rateBox_of_cube {z : E n} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) : z ∈ rateBox n :=
  fun i _ ↦ ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩

lemma not_mem_frontier_of_cube {z : E n} (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    z ∉ frontier (rateBox n) := fun hf ↦
  hf.2 (by rw [isOpen_rateBox.interior_eq]; exact mem_rateBox_of_cube hz)

lemma total_degree (deg : ModTwoDegree n) (D : E n) : deg.deg (fmap r D) (rateBox n) = 1 := by
  set c : E n := fun _ ↦ 1 / 2
  set H : ℝ → E n → E n := fun t z ↦ z - ((1 - t) • clamp (inner r D z) + t • c) with hH
  have h0 : fmap r D = H 0 := by funext z; simp [hH, fmap]
  have h1 : H 1 = fun z ↦ z - c := by funext z; simp [hH]
  have hcont : Continuous (uncurry H) := by
    have hK : Continuous fun z : E n ↦ clamp (inner r D z) :=
      continuous_clamp.comp ((continuous_inner r).comp (continuous_const.prodMk continuous_id))
    exact continuous_snd.sub (((continuous_const.sub continuous_fst).smul
      (hK.comp continuous_snd)).add (continuous_fst.smul continuous_const))
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier (rateBox n), H t z ≠ 0 := by
    intro t ht z hz hHz
    apply not_mem_frontier_of_cube _ hz
    intro i
    have e := congrFun hHz i
    simp only [hH, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    have hv := clamp_isRate (inner r D z) i
    have hc : c i = 1 / 2 := rfl
    rw [hc] at e
    constructor <;> nlinarith [ht.1, ht.2, hv.1, hv.2]
  rw [h0, deg.homotopy H (rateBox n) isOpen_rateBox isBounded_rateBox hcont.continuousOn hzero,
    h1]
  exact deg.normalization _ c isOpen_rateBox isBounded_rateBox
    (mem_rateBox_of_cube fun _ ↦ ⟨by norm_num, by norm_num⟩)

end Sublevel.Concrete
