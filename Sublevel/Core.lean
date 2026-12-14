import Sublevel.Degree
import Sublevel.Topology.RootDeg
import Sublevel.Topology.Components

/-!
# The abstract sublevel theorem (Section 3)

This file states Section 3 of the paper for abstract data. `B` is the input
box, `L` the continuous function of Section 2, `f D` the projected Nash map
with input `D`, whose zeros (roots) are the one-date Nash profiles, and
`Y D z` the output of the root `z`. The fields are exactly the properties
that Section 3 uses. `Sublevel.no_core` derives a contradiction from them.

## Proof map

* `CoreHyp.outDeg D C` is `I(C, ·)` at `D`: the degree of the roots at `D`
  with output in `C`. `CoreHyp.actDeg` counts only active roots.
* Lemma S: `lemmaS` (in `Topology/RootDeg`), applied in
  `CoreHyp.outDeg_eventually` and `CoreHyp.actDeg_eventually`. The finite
  subcover of Lemma S(ii) is `CoreHyp.actDeg_locConst`.
* `I(C, C)` is constant on `C`: `CoreHyp.outDeg_const`.
* Idle contributes one: `CoreHyp.outDeg_eq_one`.
* Inside `no_core`: the cover-minimal component `V` (`Nat.find`), Lemma A
  (`hvpos`), the mountain-pass level `b = sInf J` with `J` the levels whose
  component of `v` meets `T`, the zero set `F` of the active degree vector,
  the claim that components meeting `F` miss `T` (`hQ`), `F` avoids the
  `η`-strip (`hP3`), `F` and `K_b \ F` are closed, and the final shell
  `{infDist · F = r / 2}` above level `b`, which every component of `v`
  slightly above `b` must cross on its way to `T`.
-/

namespace Sublevel

open Set Filter Topology Metric

variable {n : ℕ}

/-- The open rate box `(-1, 2)ⁿ`. -/
def rateBox (n : ℕ) : Set (E n) := Set.pi univ fun _ ↦ Ioo (-1 : ℝ) 2

/-- The hypotheses of Section 3. -/
structure CoreHyp (n : ℕ) (deg : ModTwoDegree n) where
  B : Set (E n)
  B_compact : IsCompact B
  B_convex : Convex ℝ B
  L : E n → ℝ
  L_cont : ContinuousOn L B
  f : E n → E n → E n
  f_cont : Continuous (Function.uncurry f)
  Y : E n → E n → E n
  Y_cont : Continuous (Function.uncurry Y)
  /-- Roots lie in the unit cube. -/
  roots_cube : ∀ D ∈ B, ∀ z, f D z = 0 → ∀ i, 0 ≤ z i ∧ z i ≤ 1
  /-- Outputs of roots stay in the box. -/
  out_mem : ∀ D ∈ B, ∀ z, f D z = 0 → Y D z ∈ B
  /-- Total degree one. -/
  total : ∀ D ∈ B, deg.deg (f D) (rateBox n) = 1
  /-- Idle returns its input. -/
  idle_out : ∀ D, Y D 0 = D
  /-- A negative coordinate excludes idle. -/
  idle_neg : ∀ D ∈ B, (∃ i, D i < 0) → f D 0 ≠ 0
  /-- At strictly positive inputs the map is the identity near idle,
  uniformly for nearby inputs. -/
  idle_id : ∀ D ∈ B, (∀ i, 0 < D i) →
    ∃ ρ > 0, ∀ᶠ D' in 𝓝 D, ∀ z : E n, ‖z‖ < ρ → f D' z = z
  /-- Every active root strictly lowers `L`. -/
  descent : ∀ D ∈ B, ∀ z, f D z = 0 → z ≠ 0 → L (Y D z) < L D
  /-- The set `T` of inputs with a nonpositive coordinate is nonempty. -/
  T_nonempty : ∃ D ∈ B, ∃ i, D i ≤ 0
  /-- The boundary estimate of Section 2. -/
  boundary : ∃ η > 0, ∃ δ > 0, ∀ D ∈ B, (∀ i, 0 ≤ D i) → (∃ i, D i ≤ η) →
    ∃ γ : ℝ → E n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = D ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B) ∧ (∃ i, γ 1 i ≤ 0) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, L (γ t) < L D) ∧ L (γ 1) ≤ L D - δ

namespace SecThree

/-- The closed unit cube `[0, 1]ⁿ`. -/
def unitCube (n : ℕ) : Set (E n) := Set.pi univ fun _ ↦ Icc (0 : ℝ) 1

theorem isCompact_unitCube : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem unitCube_subset_rateBox : unitCube n ⊆ rateBox n :=
  pi_mono fun _ _ => Icc_subset_Ioo (by norm_num) (by norm_num)

theorem isOpen_rateBox : IsOpen (rateBox n) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem isBounded_rateBox : Bornology.IsBounded (rateBox n) := by
  refine (Metric.isBounded_ball (x := (0 : E n)) (r := 3)).subset fun z hz => ?_
  rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
  intro i
  have := hz i (mem_univ i)
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [this.1, this.2]

theorem isOpen_pos : IsOpen {x : E n | ∀ i, 0 < x i} := by
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

end SecThree

open SecThree

namespace CoreHyp

variable {deg : ModTwoDegree n} (h : CoreHyp n deg)

theorem root_mem_cube {D z : E n} (hD : D ∈ h.B) (hz : h.f D z = 0) : z ∈ unitCube n :=
  fun i _ => h.roots_cube D hD z hz i

theorem f_cont' (D : E n) : Continuous (h.f D) := h.f_cont.uncurry_left D

theorem Y_cont' (D : E n) : Continuous (h.Y D) := h.Y_cont.uncurry_left D

theorem out_le {D z : E n} (hD : D ∈ h.B) (hz : h.f D z = 0) : h.L (h.Y D z) ≤ h.L D := by
  by_cases h0 : z = 0
  · subst h0
    rw [h.idle_out]
  · exact (h.descent D hD z hz h0).le

theorem out_mem_subl {c : ℝ} {D z : E n} (hD : D ∈ subl h.B h.L c) (hz : h.f D z = 0) :
    h.Y D z ∈ subl h.B h.L c :=
  ⟨h.out_mem D hD.1 z hz, (h.out_le hD.1 hz).trans_lt hD.2⟩

/-- The degree of the roots at `D` with output in `C`. -/
noncomputable def outDeg (D : E n) (C : Set (E n)) : ZMod 2 :=
  rootDeg deg (rateBox n) (h.f D) {z | h.f D z = 0 ∧ h.Y D z ∈ C}

/-- The degree of the active roots at `D` with output in `C`. -/
noncomputable def actDeg (D : E n) (C : Set (E n)) : ZMod 2 :=
  rootDeg deg (rateBox n) (h.f D) {z | h.f D z = 0 ∧ z ≠ 0 ∧ h.Y D z ∈ C}

/-- Lemma S(i) for outputs in a component: the degree is locally constant on
the sublevel. -/
theorem outDeg_eventually {c : ℝ} {D₀ : E n} (hD₀ : D₀ ∈ subl h.B h.L c) (p : E n) :
    ∀ᶠ D in 𝓝[h.B] D₀,
      h.outDeg D (sublComp h.B h.L c p) = h.outDeg D₀ (sublComp h.B h.L c p) := by
  obtain ⟨U, hU, hUB⟩ := sublComp_open h.B_convex h.L_cont c p
  obtain ⟨U', hU', hU'B⟩ := subl_diff_open h.B_convex h.L_cont c p
  have hM : IsOpen {q : E n × E n | h.Y q.1 q.2 ∈ U} := hU.preimage h.Y_cont
  have hM' : IsOpen {q : E n × E n | h.Y q.1 q.2 ∈ U'} := hU'.preimage h.Y_cont
  have hset : ∀ D ∈ h.B, {z | h.f D z = 0 ∧ h.Y D z ∈ U} =
      {z | h.f D z = 0 ∧ h.Y D z ∈ sublComp h.B h.L c p} := by
    intro D hD
    ext z
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨h0, hy⟩
      refine ⟨h0, ?_⟩
      rw [← hUB]
      exact ⟨hy, h.out_mem D hD z h0⟩
    · rintro ⟨h0, hy⟩
      refine ⟨h0, ?_⟩
      rw [← hUB] at hy
      exact hy.1
  have hdisj : ∀ᶠ D in 𝓝[h.B] D₀, ∀ z, h.f D z = 0 →
      (D, z) ∈ {q : E n × E n | h.Y q.1 q.2 ∈ U} → (D, z) ∉ {q : E n × E n | h.Y q.1 q.2 ∈ U'} := by
    filter_upwards [self_mem_nhdsWithin] with D hDB z h0 hm hm'
    have h1 : h.Y D z ∈ U ∩ h.B := ⟨hm, h.out_mem D hDB z h0⟩
    have h2 : h.Y D z ∈ U' ∩ h.B := ⟨hm', h.out_mem D hDB z h0⟩
    rw [hUB] at h1
    rw [hU'B] at h2
    exact h2.2 h1
  have hcov : ∀ z, h.f D₀ z = 0 → (D₀, z) ∈ {q : E n × E n | h.Y q.1 q.2 ∈ U} ∨
      (D₀, z) ∈ {q : E n × E n | h.Y q.1 q.2 ∈ U'} := by
    intro z h0
    have hy := h.out_mem_subl hD₀ h0
    by_cases hyc : h.Y D₀ z ∈ sublComp h.B h.L c p
    · left
      rw [← hUB] at hyc
      exact hyc.1
    · right
      have : h.Y D₀ z ∈ subl h.B h.L c \ sublComp h.B h.L c p := ⟨hy, hyc⟩
      rw [← hU'B] at this
      exact this.1
  have hS := lemmaS (deg := deg) h.B_convex isOpen_rateBox isBounded_rateBox isCompact_unitCube
    unitCube_subset_rateBox h.f_cont (fun D hD z hz => h.root_mem_cube hD hz) hD₀.1 hM hM'
    hdisj hcov
  filter_upwards [hS, self_mem_nhdsWithin] with D hD hDB
  have := hD.2
  rw [hset D hDB, hset D₀ hD₀.1] at this
  exact this

/-- `I(C, C)` is constant on `C`. -/
theorem outDeg_const {c : ℝ} {p x x' : E n} (hx : x ∈ sublComp h.B h.L c p)
    (hx' : x' ∈ sublComp h.B h.L c p) :
    h.outDeg x (sublComp h.B h.L c p) = h.outDeg x' (sublComp h.B h.L c p) :=
  preconn_eq_of_eventually_eq sublComp_preconn sublComp_subset_B
    (g := (h.outDeg · (sublComp h.B h.L c p)))
    (fun _ hD => h.outDeg_eventually (sublComp_subset hD) p) hx hx'

/-- Lemma S for the active roots with output in a component, at a strictly
positive input. -/
theorem actDeg_eventually {c : ℝ} {x : E n} (hx : x ∈ h.B) (hpos : ∀ i, 0 < x i)
    (hLx : h.L x ≤ c) (p : E n) :
    ∀ᶠ x' in 𝓝[h.B] x,
      (∃ N, Isolates (rateBox n) (h.f x')
        {z | h.f x' z = 0 ∧ z ≠ 0 ∧ h.Y x' z ∈ sublComp h.B h.L c p} N) ∧
      h.actDeg x' (sublComp h.B h.L c p) = h.actDeg x (sublComp h.B h.L c p) := by
  obtain ⟨ρ, hρ, hid⟩ := h.idle_id x hx hpos
  obtain ⟨U, hU, hUB⟩ := sublComp_open h.B_convex h.L_cont c p
  obtain ⟨U', hU', hU'B⟩ := subl_diff_open h.B_convex h.L_cont c p
  let M : Set (E n × E n) := {q | q.2 ≠ 0 ∧ h.Y q.1 q.2 ∈ U}
  let M' : Set (E n × E n) := {q | ‖q.2‖ < ρ} ∪ {q | h.Y q.1 q.2 ∈ U'}
  have hM : IsOpen M :=
    (isOpen_ne_fun continuous_snd continuous_const).inter (hU.preimage h.Y_cont)
  have hM' : IsOpen M' :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).union
      (hU'.preimage h.Y_cont)
  have hset : ∀ D ∈ h.B, {z | h.f D z = 0 ∧ (D, z) ∈ M} =
      {z | h.f D z = 0 ∧ z ≠ 0 ∧ h.Y D z ∈ sublComp h.B h.L c p} := by
    intro D hD
    ext z
    constructor
    · rintro ⟨h0, hz, hy⟩
      refine ⟨h0, hz, ?_⟩
      rw [← hUB]
      exact ⟨hy, h.out_mem D hD z h0⟩
    · rintro ⟨h0, hz, hy⟩
      refine ⟨h0, hz, ?_⟩
      rw [← hUB] at hy
      exact hy.1
  have hdisj : ∀ᶠ D in 𝓝[h.B] x, ∀ z, h.f D z = 0 → (D, z) ∈ M → (D, z) ∉ M' := by
    have hid' : ∀ᶠ D in 𝓝[h.B] x, ∀ z : E n, ‖z‖ < ρ → h.f D z = z :=
      hid.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hid'] with D hDB hDid
    intro z h0 hm hm'
    rcases hm' with hm' | hm'
    · exact hm.1 ((hDid z hm').symm.trans h0)
    · have h1 : h.Y D z ∈ U ∩ h.B := ⟨hm.2, h.out_mem D hDB z h0⟩
      have h2 : h.Y D z ∈ U' ∩ h.B := ⟨hm', h.out_mem D hDB z h0⟩
      rw [hUB] at h1
      rw [hU'B] at h2
      exact h2.2 h1
  have hcov : ∀ z, h.f x z = 0 → (x, z) ∈ M ∨ (x, z) ∈ M' := by
    intro z h0
    by_cases hz : z = 0
    · right
      left
      show ‖z‖ < ρ
      rw [hz, norm_zero]
      exact hρ
    · have hy : h.Y x z ∈ subl h.B h.L c :=
        ⟨h.out_mem x hx z h0, (h.descent x hx z h0 hz).trans_le hLx⟩
      by_cases hyc : h.Y x z ∈ sublComp h.B h.L c p
      · left
        rw [← hUB] at hyc
        exact ⟨hz, hyc.1⟩
      · right
        right
        have : h.Y x z ∈ subl h.B h.L c \ sublComp h.B h.L c p := ⟨hy, hyc⟩
        rw [← hU'B] at this
        exact this.1
  have hS := lemmaS (deg := deg) h.B_convex isOpen_rateBox isBounded_rateBox isCompact_unitCube
    unitCube_subset_rateBox h.f_cont (fun D hD z hz => h.root_mem_cube hD hz) hx hM hM'
    hdisj hcov
  filter_upwards [hS, self_mem_nhdsWithin] with D hD hDB
  rw [hset D hDB, hset x hx] at hD
  exact hD

/-- Lemma S(ii): the active degree vector towards the components below `c` is
locally constant at a strictly positive input with `L ≤ c`. -/
theorem actDeg_locConst {c : ℝ} {x : E n} (hx : x ∈ h.B) (hpos : ∀ i, 0 < x i)
    (hLx : h.L x ≤ c) :
    ∀ᶠ x' in 𝓝[h.B] x, ∀ y,
      h.actDeg x' (sublComp h.B h.L c y) = h.actDeg x (sublComp h.B h.L c y) := by
  obtain ⟨ρ, hρ, hid⟩ := h.idle_id x hx hpos
  choose Uo hUo hUoB using fun p => sublComp_open h.B_convex h.L_cont c p
  let A : Set (E n) := {z | z ∈ unitCube n ∧ h.f x z = 0 ∧ ρ ≤ ‖z‖}
  have hAc : IsCompact A := isCompact_unitCube.of_isClosed_subset
    (isCompact_unitCube.isClosed.inter ((isClosed_eq (h.f_cont' x) continuous_const).inter
      (isClosed_le continuous_const continuous_norm))) (fun z hz => hz.1)
  have hcovA : A ⊆ ⋃ p, {z | h.Y x z ∈ Uo p} := by
    rintro z ⟨-, h0, hz⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hz
      linarith
    have hy : h.Y x z ∈ subl h.B h.L c :=
      ⟨h.out_mem x hx z h0, (h.descent x hx z h0 hz0).trans_le hLx⟩
    have : h.Y x z ∈ Uo (h.Y x z) ∩ h.B := by
      rw [hUoB]
      exact mem_sublComp_self hy
    exact mem_iUnion.2 ⟨_, this.1⟩
  obtain ⟨t, ht⟩ := hAc.elim_finite_subcover (fun p => {z | h.Y x z ∈ Uo p})
    (fun p => (hUo p).preimage (h.Y_cont' x)) hcovA
  let Q : Set (E n × E n) := {q | ‖q.2‖ < ρ} ∪ ⋃ p ∈ t, {q | h.Y q.1 q.2 ∈ Uo p}
  have hQ : IsOpen Q :=
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).union
      (isOpen_biUnion fun p _ => (hUo p).preimage h.Y_cont)
  have h₀Q : ∀ z ∈ unitCube n, h.f x z = 0 → (x, z) ∈ Q := by
    intro z hz h0
    by_cases hzρ : ‖z‖ < ρ
    · exact Or.inl hzρ
    · have hzA : z ∈ A := ⟨hz, h0, not_lt.1 hzρ⟩
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht hzA)
      exact Or.inr (mem_iUnion₂.2 ⟨p, hp, hzp⟩)
  have hev := eventually_forall_roots h.f_cont isCompact_unitCube hQ h₀Q
  have hall : ∀ᶠ x' in 𝓝[h.B] x, ∀ p ∈ t,
      h.actDeg x' (sublComp h.B h.L c p) = h.actDeg x (sublComp h.B h.L c p) :=
    (eventually_all_finset t).2 fun p _ => (h.actDeg_eventually hx hpos hLx p).mono
      fun _ hh => hh.2
  have hempty : ∀ D ∈ h.B, (∀ z ∈ unitCube n, h.f D z = 0 → (D, z) ∈ Q) →
      (∀ z : E n, ‖z‖ < ρ → h.f D z = z) → ∀ y,
      (∀ p ∈ t, sublComp h.B h.L c y ≠ sublComp h.B h.L c p) →
      {z | h.f D z = 0 ∧ z ≠ 0 ∧ h.Y D z ∈ sublComp h.B h.L c y} = ∅ := by
    intro D hDB hDQ hDid y hy
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro z ⟨h0, hz, hyc⟩
    rcases hDQ z (h.root_mem_cube hDB h0) h0 with hq | hq
    · exact hz ((hDid z hq).symm.trans h0)
    · obtain ⟨p, hp, hpU⟩ := mem_iUnion₂.1 hq
      have : h.Y D z ∈ Uo p ∩ h.B := ⟨hpU, h.out_mem D hDB z h0⟩
      rw [hUoB] at this
      exact hy p hp (sublComp_eq_of_common hyc this)
  have hev' : ∀ᶠ x' in 𝓝[h.B] x, ∀ z ∈ unitCube n, h.f x' z = 0 → (x', z) ∈ Q :=
    hev.filter_mono nhdsWithin_le_nhds
  have hid' : ∀ᶠ x' in 𝓝[h.B] x, ∀ z : E n, ‖z‖ < ρ → h.f x' z = z :=
    hid.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev', hid', hall] with x' hx'B hx'Q hx'id hx'all
  intro y
  by_cases hy : ∃ p ∈ t, sublComp h.B h.L c y = sublComp h.B h.L c p
  · obtain ⟨p, hp, e⟩ := hy
    rw [e]
    exact hx'all p hp
  · push Not at hy
    unfold actDeg
    rw [hempty x' hx'B hx'Q hx'id y hy, hempty x hx h₀Q hid.self_of_nhds y hy,
      rootDeg_empty isBounded_rateBox (h.f_cont' x'),
      rootDeg_empty isBounded_rateBox (h.f_cont' x)]

/-- At a strictly positive point of a component with active degree zero
towards it, idle gives self-degree one. -/
theorem outDeg_eq_one {c : ℝ} {x y : E n} (hx : x ∈ sublComp h.B h.L c y)
    (hpos : ∀ i, 0 < x i) (hact : h.actDeg x (sublComp h.B h.L c y) = 0) :
    h.outDeg x (sublComp h.B h.L c y) = 1 := by
  have hxS := sublComp_subset hx
  obtain ⟨ρ, hρ, hid⟩ := h.idle_id x hxS.1 hpos
  have hid0 : ∀ z : E n, ‖z‖ < ρ → h.f x z = z := hid.self_of_nhds
  have hr₀pos : 0 < min ρ 1 / 2 := by positivity
  have hr₀ρ : min ρ 1 / 2 < ρ := by have := min_le_left ρ 1; linarith
  have hr₀1 : min ρ 1 / 2 < 1 := by have := min_le_right ρ 1; linarith
  have hball : ball (0 : E n) (min ρ 1 / 2) ⊆ rateBox n := by
    intro z hz i _
    have h1 : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
    rw [mem_ball_zero_iff] at hz
    rw [Real.norm_eq_abs] at h1
    have := abs_lt.1 (h1.trans_lt (hz.trans hr₀1))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hf00 : h.f x 0 = 0 := hid0 0 (by rw [norm_zero]; exact hρ)
  have iso0 : Isolates (rateBox n) (h.f x) {0} (ball 0 (min ρ 1 / 2)) := by
    refine ⟨isOpen_ball, hball, singleton_subset_iff.2 (mem_ball_self hr₀pos), ?_⟩
    intro z hz h0
    rw [closure_ball _ hr₀pos.ne', mem_closedBall_zero_iff] at hz
    have := hid0 z (hz.trans_lt hr₀ρ)
    exact this.symm.trans h0
  have deg0 : rootDeg deg (rateBox n) (h.f x) {0} = 1 := by
    rw [rootDeg_eq isBounded_rateBox (h.f_cont' x) iso0,
      deg.congr (h.f x) (fun z => z - 0) (ball 0 (min ρ 1 / 2)) ?_]
    · exact deg.normalization _ 0 isOpen_ball isBounded_ball (mem_ball_self hr₀pos)
    · intro z hz
      rw [closure_ball _ hr₀pos.ne', mem_closedBall_zero_iff] at hz
      simp only [sub_zero]
      exact hid0 z (hz.trans_lt hr₀ρ)
  obtain ⟨N, hN⟩ := ((h.actDeg_eventually hxS.1 hpos hxS.2.le y).self_of_nhdsWithin hxS.1).1
  have hunion : {z | h.f x z = 0 ∧ h.Y x z ∈ sublComp h.B h.L c y} =
      {0} ∪ {z | h.f x z = 0 ∧ z ≠ 0 ∧ h.Y x z ∈ sublComp h.B h.L c y} := by
    ext z
    simp only [mem_setOf_eq, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨h0, hy⟩
      by_cases hz : z = 0
      · exact Or.inl hz
      · exact Or.inr ⟨h0, hz, hy⟩
    · rintro (rfl | ⟨h0, -, hy⟩)
      · refine ⟨hf00, ?_⟩
        rw [h.idle_out]
        exact hx
      · exact ⟨h0, hy⟩
  unfold outDeg
  rw [hunion, rootDeg_union isBounded_rateBox (h.f_cont' x) ?_ (fun z hz => hz.1) ?_ iso0 hN,
    deg0]
  · unfold actDeg at hact
    rw [hact, add_zero]
  · intro z hz
    rw [mem_singleton_iff.1 hz]
    exact hf00
  · exact disjoint_left.2 fun z hz hz' => hz'.2.1 (mem_singleton_iff.1 hz)

end CoreHyp

/-- Section 3: the hypotheses are contradictory. -/
theorem no_core (deg : ModTwoDegree n) (h : CoreHyp n deg) : False := by
  classical
  obtain ⟨η, hη, δ, hδ, hbd⟩ := h.boundary
  obtain ⟨Dt, hDtB, hDtT⟩ := h.T_nonempty
  -- a finite cover of `B` by convex sets of oscillation below `δ`
  obtain ⟨ε, hε, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (h.B_compact.uniformContinuousOn_of_continuous h.L_cont) δ hδ
  obtain ⟨t, -, htfin, hcov⟩ := finite_cover_balls_of_compact h.B_compact (half_pos hε)
  let T : Set (E n) := {x | x ∈ h.B ∧ ∃ i, x i ≤ 0}
  let cnt : Set (E n) → ℕ := fun V =>
    (htfin.toFinset.filter fun c => (ball c (ε / 2) ∩ h.B ∩ V).Nonempty).card
  let qual : ℝ → E n → Prop := fun a y => y ∈ subl h.B h.L a ∧
    (sublComp h.B h.L a y ∩ T).Nonempty ∧
    ∃ x ∈ sublComp h.B h.L a y, h.outDeg x (sublComp h.B h.L a y) = 1
  -- the whole box qualifies
  have hq0 : ∃ a, qual a Dt := by
    obtain ⟨xM, -, hxM⟩ := h.B_compact.exists_isMaxOn ⟨Dt, hDtB⟩ h.L_cont
    have hS : subl h.B h.L (h.L xM + 1) = h.B := by
      ext x
      constructor
      · exact fun hx => hx.1
      · intro hx
        exact ⟨hx, (isMaxOn_iff.1 hxM x hx).trans_lt (lt_add_one _)⟩
    have hC : sublComp h.B h.L (h.L xM + 1) Dt = h.B := by
      unfold sublComp
      rw [hS]
      exact h.B_convex.isPreconnected.connectedComponentIn hDtB
    have hroots : {z | h.f Dt z = 0 ∧ h.Y Dt z ∈ h.B} = {z | h.f Dt z = 0} := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, h.out_mem Dt hDtB z hz⟩⟩
    have hiso : Isolates (rateBox n) (h.f Dt) {z | h.f Dt z = 0} (rateBox n) :=
      ⟨isOpen_rateBox, subset_rfl, fun z hz => unitCube_subset_rateBox (h.root_mem_cube hDtB hz),
        fun z _ hz => hz⟩
    refine ⟨h.L xM + 1, ?_, ?_, Dt, ?_, ?_⟩
    · rw [hS]
      exact hDtB
    · rw [hC]
      exact ⟨Dt, hDtB, hDtB, hDtT⟩
    · rw [hC]
      exact hDtB
    · rw [hC]
      unfold CoreHyp.outDeg
      rw [hroots, rootDeg_eq isBounded_rateBox (h.f_cont' Dt) hiso]
      exact h.total Dt hDtB
  -- the cover-minimal qualifying component `V`
  have hex : ∃ k, ∃ a y, qual a y ∧ cnt (sublComp h.B h.L a y) = k := by
    obtain ⟨a, ha⟩ := hq0
    exact ⟨_, a, Dt, ha, rfl⟩
  obtain ⟨a, y₀, ⟨hy₀S, ⟨t₀, ht₀V, ht₀T⟩, x₁, hx₁V, hx₁⟩, hk⟩ := Nat.find_spec hex
  have hmin : ∀ a' y', qual a' y' →
      cnt (sublComp h.B h.L a y₀) ≤ cnt (sublComp h.B h.L a' y') := by
    intro a' y' hq'
    rw [hk]
    exact Nat.find_min' hex ⟨a', y', hq', rfl⟩
  -- a minimizer `v` of `L` on `V`
  have hKc : IsCompact {x | x ∈ sublComp h.B h.L a y₀ ∧ h.L x ≤ h.L y₀} :=
    h.B_compact.of_isClosed_subset
      (isClosed_sublComp_le h.B_convex h.B_compact.isClosed h.L_cont hy₀S.2 y₀)
      (fun x hx => sublComp_subset_B hx.1)
  obtain ⟨v, ⟨hvV, -⟩, hvmin'⟩ := hKc.exists_isMinOn ⟨y₀, mem_sublComp_self hy₀S, le_rfl⟩
    (h.L_cont.mono fun x hx => sublComp_subset_B hx.1)
  have hvmin : ∀ y ∈ sublComp h.B h.L a y₀, h.L v ≤ h.L y := by
    intro y hy
    by_cases hyl : h.L y ≤ h.L y₀
    · exact isMinOn_iff.1 hvmin' y ⟨hy, hyl⟩
    · exact (isMinOn_iff.1 hvmin' y₀ ⟨mem_sublComp_self hy₀S, le_rfl⟩).trans (not_le.1 hyl).le
  have hvB : v ∈ h.B := sublComp_subset_B hvV
  have hvS : v ∈ subl h.B h.L a := sublComp_subset hvV
  have hVv : sublComp h.B h.L a v = sublComp h.B h.L a y₀ := sublComp_eq_of_mem hvV
  -- Lemma A
  have hvpos : ∀ i, η < v i := by
    by_contra hcon
    push Not at hcon
    have hvdeg : h.outDeg v (sublComp h.B h.L a y₀) = 1 := (h.outDeg_const hvV hx₁V).trans hx₁
    by_cases hneg : ∃ i, v i < 0
    · have hf0 := h.idle_neg v hvB hneg
      have he : {z | h.f v z = 0 ∧ h.Y v z ∈ sublComp h.B h.L a y₀} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 ?_
        rintro z ⟨h0, hz⟩
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact hf0 h0
        exact absurd (hvmin _ hz) (not_le.2 (h.descent v hvB z h0 hz0))
      unfold CoreHyp.outDeg at hvdeg
      rw [he, rootDeg_empty isBounded_rateBox (h.f_cont' v)] at hvdeg
      exact absurd hvdeg (by decide)
    · push Not at hneg
      obtain ⟨γ, hγc, hγ0, hγB, -, hγlt, -⟩ := hbd v hvB hneg hcon
      have := path_mem_sublComp hγc hγ0 hγB hγlt hvS 1 ⟨zero_le_one, le_rfl⟩
      rw [hVv] at this
      exact absurd (hvmin _ this) (not_le.2 (hγlt 1 ⟨zero_lt_one, le_rfl⟩))
  -- the mountain-pass level `b`
  have hJlow : ∀ c, c ≤ a → (sublComp h.B h.L c v ∩ T).Nonempty → h.L v + δ ≤ c := by
    rintro c hca ⟨t₁, ht₁, ht₁T⟩
    have hvc : v ∈ subl h.B h.L c := mem_subl_of_nonempty ⟨t₁, ht₁⟩
    obtain ⟨x, hxc, hx0, hxη⟩ :
        ∃ x ∈ sublComp h.B h.L c v, (∀ i, 0 ≤ x i) ∧ ∃ i, x i ≤ η := by
      by_contra hno
      push Not at hno
      have ht₁neg : ∃ i, t₁ i < 0 := by
        by_contra hc
        push Not at hc
        obtain ⟨i, hi⟩ := ht₁T.2
        have := hno t₁ ht₁ hc i
        linarith
      have hu : IsOpen {x : E n | ∀ i, η < x i} := by
        simp only [setOf_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
      have hu' : IsOpen {x : E n | ∃ i, x i < 0} := by
        simp only [setOf_exists]
        exact isOpen_iUnion fun i => isOpen_lt (continuous_apply i) continuous_const
      obtain ⟨w, -, hw1, hw2⟩ := (sublComp_preconn (B := h.B) (L := h.L) (c := c) (y := v))
        _ _ hu hu' (fun x hx => by
          by_cases h0 : ∀ i, 0 ≤ x i
          · exact Or.inl (hno x hx h0)
          · push Not at h0
            exact Or.inr h0)
        ⟨v, mem_sublComp_self hvc, hvpos⟩ ⟨t₁, ht₁, ht₁neg⟩
      obtain ⟨i, hi⟩ := hw2
      linarith [hw1 i]
    have hxB : x ∈ h.B := sublComp_subset_B hxc
    obtain ⟨γ, hγc, hγ0, hγB, -, hγlt, hγδ⟩ := hbd x hxB hx0 hxη
    have h1 := path_mem_sublComp hγc hγ0 hγB hγlt (sublComp_subset hxc) 1 ⟨zero_le_one, le_rfl⟩
    rw [sublComp_eq_of_mem hxc] at h1
    have h2 : γ 1 ∈ sublComp h.B h.L a y₀ := by
      rw [← hVv]
      exact sublComp_mono hca h1
    have := hvmin _ h2
    linarith [(sublComp_subset hxc).2]
  have ht₀v : t₀ ∈ sublComp h.B h.L a v := by
    rw [hVv]
    exact ht₀V
  let J : Set ℝ := {c | c ≤ a ∧ (sublComp h.B h.L c v ∩ T).Nonempty}
  have hJne : J.Nonempty := ⟨a, le_rfl, t₀, ht₀v, ht₀T⟩
  have hJbdd : BddBelow J := ⟨h.L v + δ, fun c hc => hJlow c hc.1 hc.2⟩
  have hb1 : h.L v + δ ≤ sInf J := le_csInf hJne fun c hc => hJlow c hc.1 hc.2
  have hba : sInf J < a := by
    obtain ⟨c, hc, hc'⟩ := exists_lt_mem_sublComp h.B_convex h.L_cont hvS ht₀v
    exact (csInf_le hJbdd ⟨hc.le, t₀, hc', ht₀T⟩).trans_lt hc
  have hC0T : ∀ w ∈ sublComp h.B h.L (sInf J) v, w ∉ T := by
    intro w hw hwT
    obtain ⟨c, hc, hc'⟩ :=
      exists_lt_mem_sublComp h.B_convex h.L_cont (mem_subl_of_nonempty ⟨w, hw⟩) hw
    exact absurd (csInf_le hJbdd ⟨hc.le.trans hba.le, w, hc', hwT⟩) (not_le.2 hc)
  have hJup : ∀ c, sInf J < c → c ≤ a → (sublComp h.B h.L c v ∩ T).Nonempty := by
    intro c hbc hca
    obtain ⟨c', hc'J, hc'c⟩ := exists_lt_of_csInf_lt hJne hbc
    obtain ⟨w, hw, hwT⟩ := hc'J.2
    exact ⟨w, sublComp_mono hc'c.le hw, hwT⟩
  generalize sInf J = b at hb1 hba hC0T hJup
  have hvb : h.L v ≤ b := by linarith
  -- the cover sets containing `v` lie in the component `C₀` of `v` below `b`
  obtain ⟨c₀, hc₀t, hvc₀⟩ := mem_iUnion₂.1 (hcov hvB)
  have hPv : ball c₀ (ε / 2) ∩ h.B ⊆ sublComp h.B h.L b v := by
    refine subset_sublComp ((convex_ball c₀ _).inter h.B_convex).isPreconnected
      ⟨hvc₀, hvB⟩ ?_
    rintro y ⟨hy, hyB⟩
    refine ⟨hyB, ?_⟩
    have hd : dist y v < ε := by
      have := dist_triangle y c₀ v
      rw [mem_ball] at hy hvc₀
      rw [dist_comm c₀ v] at this
      linarith
    have := hunif y hyB v hvB hd
    rw [Real.dist_eq] at this
    linarith [le_abs_self (h.L y - h.L v)]
  -- a component below `b` in `V` that meets `T` has self-degree different from one
  have hQ : ∀ y ∈ sublComp h.B h.L a y₀, h.L y < b → (sublComp h.B h.L b y ∩ T).Nonempty →
      ∀ x ∈ sublComp h.B h.L b y, h.outDeg x (sublComp h.B h.L b y) ≠ 1 := by
    intro y hyV hyb hyT x hx hx1
    have hyB := sublComp_subset_B hyV
    have hle := hmin b y ⟨⟨hyB, hyb⟩, hyT, x, hx, hx1⟩
    have hsub : sublComp h.B h.L b y ⊆ sublComp h.B h.L a y₀ := by
      rw [← sublComp_eq_of_mem hyV]
      exact sublComp_mono hba.le
    have hlt : cnt (sublComp h.B h.L b y) < cnt (sublComp h.B h.L a y₀) := by
      simp only [cnt]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨c₀, ?_, ?_⟩
        · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨hc₀t, v, ⟨hvc₀, hvB⟩, hvV⟩
        · rw [Finset.mem_filter]
          rintro ⟨-, w, hwP, hwC⟩
          have hw := hPv hwP
          obtain ⟨u, hu, huT⟩ := hyT
          rw [sublComp_eq_of_common hwC hw] at hu
          exact hC0T u hu huT
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        obtain ⟨hc1, w, hwP, hwC⟩ := hc
        exact ⟨hc1, w, hwP, hsub hwC⟩
    exact absurd hle (not_le.2 hlt)
  -- the zero set `F` of the active degree vector
  let F : Set (E n) := {x | x ∈ sublComp h.B h.L a y₀ ∧ h.L x ≤ b ∧ (∀ i, 0 < x i) ∧
    ∀ y ∈ sublComp h.B h.L a y₀, h.L y < b → h.actDeg x (sublComp h.B h.L b y) = 0}
  have hvF : v ∈ F := by
    refine ⟨hvV, hvb, fun i => hη.trans (hvpos i), fun y hyV hyb => ?_⟩
    have he : {z | h.f v z = 0 ∧ z ≠ 0 ∧ h.Y v z ∈ sublComp h.B h.L b y} = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨h0, hz0, hz⟩
      have hzV : h.Y v z ∈ sublComp h.B h.L a y₀ := by
        rw [← sublComp_eq_of_mem hyV]
        exact sublComp_mono hba.le hz
      exact absurd (hvmin _ hzV) (not_le.2 (h.descent v hvB z h0 hz0))
    unfold CoreHyp.actDeg
    rw [he, rootDeg_empty isBounded_rateBox (h.f_cont' v)]
  -- `F` avoids the `η`-strip
  have hP3 : ∀ x ∈ F, ∀ i, η < x i := by
    rintro x ⟨hxV, hxb, hxpos, hxact⟩
    by_contra hcon
    push Not at hcon
    have hxB := sublComp_subset_B hxV
    obtain ⟨γ, hγc, hγ0, hγB, hγT, hγlt, -⟩ := hbd x hxB (fun i => (hxpos i).le) hcon
    have hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ sublComp h.B h.L a y₀ := by
      intro s hs
      rw [← sublComp_eq_of_mem hxV]
      exact path_mem_sublComp hγc hγ0 hγB hγlt (sublComp_subset hxV) s hs
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h1' : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hy₁b : h.L (γ 1) < b := (hγlt 1 h1').trans_le hxb
    have hγC := path_tail_mem_sublComp hγc hγB hγlt hxb
    have hy₁T : (sublComp h.B h.L b (γ 1) ∩ T).Nonempty :=
      ⟨γ 1, mem_sublComp_self ⟨hγB 1 h1, hy₁b⟩, hγB 1 h1, hγT⟩
    have hno := hQ (γ 1) (hγV 1 h1) hy₁b hy₁T
    have hpev : ∀ᶠ x' in 𝓝[h.B] x, ∀ i, 0 < x' i :=
      nhdsWithin_le_nhds (isOpen_pos.mem_nhds hxpos)
    have hev : ∀ᶠ x' in 𝓝[h.B] x, (∀ i, 0 < x' i) ∧
        ∀ y, h.actDeg x' (sublComp h.B h.L b y) = h.actDeg x (sublComp h.B h.L b y) :=
      hpev.and (h.actDeg_locConst hxB hxpos hxb)
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨σ, hσ, hσγ⟩ := Metric.continuousWithinAt_iff.1 (hγc 0 ⟨le_rfl, zero_le_one⟩) r hr
    have hs : min (σ / 2) 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (half_pos hσ) one_pos, min_le_right _ _⟩
    have hsI : min (σ / 2) 1 ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have hd : dist (γ (min (σ / 2) 1)) x < r := by
      have := hσγ hsI (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith [min_le_left (σ / 2) 1])
      rwa [hγ0] at this
    obtain ⟨hpos', hact'⟩ := hrsub ⟨hd, hγB _ hsI⟩
    have hsF : γ (min (σ / 2) 1) ∈ F :=
      ⟨hγV _ hsI, ((hγlt _ hs).trans_le hxb).le, hpos',
        fun y hyV hyb => (hact' y).trans (hxact y hyV hyb)⟩
    exact hno _ (hγC _ hs)
      (h.outDeg_eq_one (hγC _ hs) hpos' (hsF.2.2.2 (γ 1) (hγV 1 h1) hy₁b))
  -- `F` and `K_b \ F` are closed
  have hKbc : IsClosed {x | x ∈ sublComp h.B h.L a y₀ ∧ h.L x ≤ b} :=
    isClosed_sublComp_le h.B_convex h.B_compact.isClosed h.L_cont hba y₀
  have hηcl : IsClosed {x : E n | ∀ i, η ≤ x i} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hFcl : IsClosed F := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hFK : F ⊆ {x | x ∈ sublComp h.B h.L a y₀ ∧ h.L x ≤ b} := fun z hz => ⟨hz.1, hz.2.1⟩
    have hFη : F ⊆ {x : E n | ∀ i, η ≤ x i} := fun z hz i => (hP3 z hz i).le
    have hxK := hKbc.closure_subset (closure_mono hFK hx)
    have hxη := hηcl.closure_subset (closure_mono hFη hx)
    have hxpos : ∀ i, 0 < x i := fun i => hη.trans_le (hxη i)
    have hxB := sublComp_subset_B hxK.1
    obtain ⟨u, hu, husub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h.actDeg_locConst hxB hxpos hxK.2)
    obtain ⟨x', hx'u, hx'F⟩ := mem_closure_iff_nhds.1 hx u hu
    have hh : ∀ y, h.actDeg x' (sublComp h.B h.L b y) = h.actDeg x (sublComp h.B h.L b y) :=
      husub ⟨hx'u, sublComp_subset_B hx'F.1⟩
    refine ⟨hxK.1, hxK.2, hxpos, fun y hyV hyb => ?_⟩
    rw [← hh y]
    exact hx'F.2.2.2 y hyV hyb
  have hKFcl : IsClosed ({x | x ∈ sublComp h.B h.L a y₀ ∧ h.L x ≤ b} \ F) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxK := hKbc.closure_subset (closure_mono sdiff_subset hx)
    refine ⟨hxK, fun hxF => ?_⟩
    have hxpos : ∀ i, 0 < x i := hxF.2.2.1
    have hxB := sublComp_subset_B hxK.1
    have hpev : ∀ᶠ x' in 𝓝[h.B] x, ∀ i, 0 < x' i :=
      nhdsWithin_le_nhds (isOpen_pos.mem_nhds hxpos)
    obtain ⟨u, hu, husub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hpev.and (h.actDeg_locConst hxB hxpos hxK.2))
    obtain ⟨x', hx'u, hx'K, hx'F⟩ := mem_closure_iff_nhds.1 hx u hu
    obtain ⟨hpos', hact'⟩ := husub ⟨hx'u, sublComp_subset_B hx'K.1⟩
    exact hx'F ⟨hx'K.1, hx'K.2, hpos', fun y hyV hyb => (hact' y).trans (hxF.2.2.2 y hyV hyb)⟩
  -- the final contradiction with the definition of `b`
  have hTc : IsClosed T := by
    have : T = h.B ∩ ⋃ i, {x : E n | x i ≤ 0} := by
      ext x
      simp [T]
    rw [this]
    exact h.B_compact.isClosed.inter
      (isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply i) continuous_const)
  obtain ⟨UV, hUV, hUVB⟩ := sublComp_open h.B_convex h.L_cont a y₀
  have hFc : IsCompact F :=
    h.B_compact.of_isClosed_subset hFcl fun x hx => sublComp_subset_B hx.1
  let O : Set (E n) := UV ∩ Tᶜ ∩ ({x | x ∈ sublComp h.B h.L a y₀ ∧ h.L x ≤ b} \ F)ᶜ
  have hO : IsOpen O := (hUV.inter hTc.isOpen_compl).inter hKFcl.isOpen_compl
  have hFO : F ⊆ O := by
    intro x hx
    refine ⟨⟨?_, ?_⟩, fun hk => hk.2 hx⟩
    · have : x ∈ UV ∩ h.B := by
        rw [hUVB]
        exact hx.1
      exact this.1
    · rintro ⟨-, i, hi⟩
      linarith [hx.2.2.1 i]
  obtain ⟨r, hr, hrO⟩ := hFc.exists_thickening_subset_open hO hFO
  have hFne : F.Nonempty := ⟨v, hvF⟩
  let Sh : Set (E n) := {x | x ∈ h.B ∧ Metric.infDist x F = r / 2}
  have hSh : ∀ x ∈ Sh, b < h.L x := by
    rintro x ⟨hxB, hxd⟩
    have hxt : x ∈ thickening r F := (mem_thickening_iff_infDist_lt hFne).2 (by linarith)
    obtain ⟨⟨hxU, -⟩, hxK⟩ := hrO hxt
    have hxV : x ∈ sublComp h.B h.L a y₀ := by
      rw [← hUVB]
      exact ⟨hxU, hxB⟩
    have hxF : x ∉ F := fun hxF => by
      rw [Metric.infDist_zero_of_mem hxF] at hxd
      linarith
    by_contra hle
    push Not at hle
    exact hxK ⟨⟨hxV, hle⟩, hxF⟩
  have hShc : IsCompact Sh :=
    h.B_compact.of_isClosed_subset
      (h.B_compact.isClosed.inter (isClosed_eq (continuous_infDist_pt F) continuous_const))
      fun x hx => hx.1
  obtain ⟨c, hbc, hca, hcSh⟩ : ∃ c, b < c ∧ c ≤ a ∧ ∀ x ∈ Sh, c ≤ h.L x := by
    rcases Sh.eq_empty_or_nonempty with he | hne
    · refine ⟨a, hba, le_rfl, fun x hx => ?_⟩
      rw [he] at hx
      exact absurd hx (notMem_empty x)
    · obtain ⟨m, hm, hmmin⟩ := hShc.exists_isMinOn hne (h.L_cont.mono fun x hx => hx.1)
      exact ⟨min (h.L m) a, lt_min (hSh m hm) hba, min_le_right _ _,
        fun x hx => (min_le_left _ _).trans (isMinOn_iff.1 hmmin x hx)⟩
  obtain ⟨t₁, ht₁, ht₁T⟩ := hJup c hbc hca
  have hvc : v ∈ sublComp h.B h.L c v := mem_sublComp_self ⟨hvB, by linarith⟩
  have ht₁r : r ≤ Metric.infDist t₁ F := by
    by_contra hlt
    push Not at hlt
    exact (hrO ((mem_thickening_iff_infDist_lt hFne).2 hlt)).1.2 ht₁T
  have hIVT := sublComp_preconn.intermediate_value hvc ht₁
    (continuous_infDist_pt F).continuousOn
  have hmem : r / 2 ∈ Icc (Metric.infDist v F) (Metric.infDist t₁ F) :=
    ⟨by rw [Metric.infDist_zero_of_mem hvF]; linarith, by linarith⟩
  obtain ⟨x, hx, hxd⟩ := hIVT hmem
  have hxSh : x ∈ Sh := ⟨sublComp_subset_B hx, hxd⟩
  exact absurd (hcSh x hxSh) (not_le.2 (sublComp_subset hx).2)

end Sublevel
