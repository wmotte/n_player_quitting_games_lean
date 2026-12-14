import Sublevel.Degree

/-!
# Components of strict sublevels in a convex set

`subl B L c = {x ∈ B | L x < c}` and `sublComp B L c y` is the connected
component of `y` in it. For convex `B` and `L` continuous on `B`, components
are open relative to `B`, and points of `B` below level `c` in the closure of a
component belong to it. All connectedness arguments of Section 3 go through
`preconn_eq_of_eventually_eq`, a constancy principle for functions that
are locally constant relative to `B`.
-/

namespace Sublevel

open Set Filter Topology Metric

/-- A function that is locally constant relative to `B` is constant on every
preconnected subset of `B`. -/
theorem preconn_eq_of_eventually_eq {X α : Type*} [TopologicalSpace X] {s B : Set X}
    (hs : IsPreconnected s) (hsB : s ⊆ B) {g : X → α}
    (hg : ∀ x ∈ s, ∀ᶠ y in 𝓝[B] x, g y = g x) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    g x = g y := by
  letI : TopologicalSpace α := ⊥
  haveI : DiscreteTopology α := ⟨rfl⟩
  refine hs.constant (fun z hz => ?_) hx hy
  show Tendsto g (𝓝[s] z) (𝓝 (g z))
  rw [nhds_discrete, tendsto_pure]
  exact (hg z hz).filter_mono (nhdsWithin_mono z hsB)

/-- A set that is a neighbourhood relative to `B` of each of its points is the
trace of an open set. -/
theorem exists_open_inter_eq {X : Type*} [TopologicalSpace X] {B W : Set X}
    (hW : ∀ x ∈ W, W ∈ 𝓝[B] x) (hWB : W ⊆ B) : ∃ U, IsOpen U ∧ U ∩ B = W := by
  choose! u hu using fun x hx => mem_nhdsWithin.1 (hW x hx)
  refine ⟨⋃ x ∈ W, u x, isOpen_biUnion fun x hx => (hu x hx).1, ?_⟩
  apply Subset.antisymm
  · rintro z ⟨hz, hzB⟩
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    exact (hu x hx).2.2 ⟨hzx, hzB⟩
  · intro z hz
    exact ⟨mem_iUnion₂.2 ⟨z, hz, (hu z hz).2.1⟩, hWB hz⟩

variable {n : ℕ} {B : Set (E n)} {L : E n → ℝ}

/-- The strict sublevel `{x ∈ B | L x < c}`. -/
def subl (B : Set (E n)) (L : E n → ℝ) (c : ℝ) : Set (E n) := {x | x ∈ B ∧ L x < c}

/-- The component of `y` in the strict sublevel below `c`. -/
def sublComp (B : Set (E n)) (L : E n → ℝ) (c : ℝ) (y : E n) : Set (E n) :=
  connectedComponentIn (subl B L c) y

theorem sublComp_subset {c : ℝ} {y : E n} : sublComp B L c y ⊆ subl B L c :=
  connectedComponentIn_subset _ _

theorem sublComp_subset_B {c : ℝ} {y : E n} : sublComp B L c y ⊆ B :=
  fun _ hx => (sublComp_subset hx).1

theorem mem_sublComp_self {c : ℝ} {y : E n} (hy : y ∈ subl B L c) : y ∈ sublComp B L c y :=
  mem_connectedComponentIn hy

theorem mem_subl_of_nonempty {c : ℝ} {y : E n} (h : (sublComp B L c y).Nonempty) :
    y ∈ subl B L c :=
  connectedComponentIn_nonempty_iff.1 h

theorem sublComp_eq_of_mem {c : ℝ} {x y : E n} (h : x ∈ sublComp B L c y) :
    sublComp B L c x = sublComp B L c y :=
  (connectedComponentIn_eq h).symm

theorem sublComp_eq_of_common {c : ℝ} {w x y : E n} (h₁ : w ∈ sublComp B L c x)
    (h₂ : w ∈ sublComp B L c y) : sublComp B L c x = sublComp B L c y :=
  (sublComp_eq_of_mem h₁).symm.trans (sublComp_eq_of_mem h₂)

theorem sublComp_mono {c c' : ℝ} (hc : c ≤ c') {y : E n} :
    sublComp B L c y ⊆ sublComp B L c' y :=
  connectedComponentIn_mono y fun _ hx => ⟨hx.1, hx.2.trans_le hc⟩

theorem sublComp_preconn {c : ℝ} {y : E n} : IsPreconnected (sublComp B L c y) :=
  isPreconnected_connectedComponentIn

theorem subset_sublComp {c : ℝ} {y : E n} {s : Set (E n)} (hs : IsPreconnected s)
    (hy : y ∈ s) (hsS : s ⊆ subl B L c) : s ⊆ sublComp B L c y :=
  hs.subset_connectedComponentIn hy hsS

theorem subl_mem_nhdsWithin (hL : ContinuousOn L B) {c : ℝ} {x : E n}
    (hx : x ∈ subl B L c) : subl B L c ∈ 𝓝[B] x := by
  have h1 : L ⁻¹' Iio c ∈ 𝓝[B] x := hL x hx.1 (Iio_mem_nhds hx.2)
  filter_upwards [self_mem_nhdsWithin, h1] with y hy1 hy2 using ⟨hy1, hy2⟩

theorem sublComp_mem_nhdsWithin (hB : Convex ℝ B) (hL : ContinuousOn L B) {c : ℝ}
    {x y : E n} (hx : x ∈ sublComp B L c y) : sublComp B L c y ∈ 𝓝[B] x := by
  have hxS : x ∈ subl B L c := sublComp_subset hx
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (subl_mem_nhdsWithin hL hxS)
  have h2 : ball x r ∩ B ⊆ sublComp B L c x :=
    subset_sublComp ((convex_ball x r).inter hB).isPreconnected ⟨mem_ball_self hr, hxS.1⟩ hsub
  rw [← sublComp_eq_of_mem hx]
  exact Metric.mem_nhdsWithin_iff.2 ⟨r, hr, h2⟩

theorem sublComp_open (hB : Convex ℝ B) (hL : ContinuousOn L B) (c : ℝ) (y : E n) :
    ∃ U, IsOpen U ∧ U ∩ B = sublComp B L c y :=
  exists_open_inter_eq (fun _ hx => sublComp_mem_nhdsWithin hB hL hx) sublComp_subset_B

theorem subl_diff_open (hB : Convex ℝ B) (hL : ContinuousOn L B) (c : ℝ) (y : E n) :
    ∃ U, IsOpen U ∧ U ∩ B = subl B L c \ sublComp B L c y := by
  refine exists_open_inter_eq (fun x hx => ?_) (fun x hx => hx.1.1)
  have hxc := mem_sublComp_self hx.1
  refine Filter.mem_of_superset (sublComp_mem_nhdsWithin hB hL hxc) fun w hw => ⟨sublComp_subset hw, ?_⟩
  intro hwy
  exact hx.2 ((sublComp_eq_of_common hw hwy) ▸ hxc)

theorem mem_sublComp_of_closure (hB : Convex ℝ B) (hL : ContinuousOn L B) {c : ℝ}
    {y z : E n} (hzB : z ∈ B) (hzc : L z < c) (hz : z ∈ closure (sublComp B L c y)) :
    z ∈ sublComp B L c y := by
  have hzS : z ∈ subl B L c := ⟨hzB, hzc⟩
  obtain ⟨u, hu, husub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (sublComp_mem_nhdsWithin hB hL (mem_sublComp_self hzS))
  obtain ⟨w, hwu, hwy⟩ := mem_closure_iff_nhds.1 hz u hu
  have hwz : w ∈ sublComp B L c z := husub ⟨hwu, sublComp_subset_B hwy⟩
  rw [← sublComp_eq_of_common hwz hwy]
  exact mem_sublComp_self hzS

theorem isClosed_sublComp_le (hB : Convex ℝ B) (hBc : IsClosed B) (hL : ContinuousOn L B)
    {c c' : ℝ} (hcc : c' < c) (y : E n) :
    IsClosed {x | x ∈ sublComp B L c y ∧ L x ≤ c'} := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hcl : IsClosed (B ∩ L ⁻¹' Iic c') := hL.preimage_isClosed_of_isClosed hBc isClosed_Iic
  have hsub : {x | x ∈ sublComp B L c y ∧ L x ≤ c'} ⊆ B ∩ L ⁻¹' Iic c' :=
    fun z hz => ⟨sublComp_subset_B hz.1, hz.2⟩
  have hx1 : x ∈ B ∩ L ⁻¹' Iic c' := hcl.closure_subset (closure_mono hsub hx)
  have hx2 : x ∈ closure (sublComp B L c y) := closure_mono (fun z hz => hz.1) hx
  exact ⟨mem_sublComp_of_closure hB hL hx1.1 (lt_of_le_of_lt hx1.2 hcc) hx2, hx1.2⟩

/-- A path whose values drop strictly after departure stays in the component
of its start. -/
theorem path_mem_sublComp {γ : ℝ → E n} {x : E n} {c : ℝ}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγ0 : γ 0 = x) (hγB : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ B)
    (hγlt : ∀ s ∈ Ioc (0 : ℝ) 1, L (γ s) < L x) (hx : x ∈ subl B L c) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ sublComp B L c x := by
  have hsub : γ '' Icc 0 1 ⊆ subl B L c := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hγB s hs, ?_⟩
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · rw [← h0, hγ0]
      exact hx.2
    · exact (hγlt s ⟨hpos, hs.2⟩).trans hx.2
  have := subset_sublComp (isPreconnected_Icc.image γ hγc)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩ hsub
  intro s hs
  exact this ⟨s, hs, rfl⟩

/-- After departure such a path stays in the component of its end at any
level `c ≥ L x`. -/
theorem path_tail_mem_sublComp {γ : ℝ → E n} {x : E n} {c : ℝ}
    (hγc : ContinuousOn γ (Icc 0 1)) (hγB : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ B)
    (hγlt : ∀ s ∈ Ioc (0 : ℝ) 1, L (γ s) < L x) (hxc : L x ≤ c) :
    ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ sublComp B L c (γ 1) := by
  have hsub : γ '' Ioc 0 1 ⊆ subl B L c := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hγB s (Ioc_subset_Icc_self hs), (hγlt s hs).trans_le hxc⟩
  have := subset_sublComp (isPreconnected_Ioc.image γ (hγc.mono Ioc_subset_Icc_self))
    ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ hsub
  intro s hs
  exact this ⟨s, hs, rfl⟩

/-- A point of the component of `v` below `a` lies in the component of `v`
below some smaller level. -/
theorem exists_lt_mem_sublComp (hB : Convex ℝ B) (hL : ContinuousOn L B) {a : ℝ}
    {v w : E n} (hv : v ∈ subl B L a) (hw : w ∈ sublComp B L a v) :
    ∃ c < a, w ∈ sublComp B L c v := by
  let W : Set (E n) := {z | ∃ c < a, z ∈ sublComp B L c v}
  have key : ∀ z ∈ sublComp B L a v, ∀ᶠ z' in 𝓝[B] z, (z' ∈ W) = (z ∈ W) := by
    intro z hz
    have hzS : z ∈ subl B L a := sublComp_subset hz
    have hzc₀ : z ∈ subl B L ((L z + a) / 2) := ⟨hzS.1, by linarith [hzS.2]⟩
    have hc₀a : (L z + a) / 2 < a := by linarith [hzS.2]
    filter_upwards [sublComp_mem_nhdsWithin hB hL (mem_sublComp_self hzc₀)] with z' hz'
    apply propext
    constructor
    · rintro ⟨c, hc, hz'c⟩
      refine ⟨max c ((L z + a) / 2), max_lt hc hc₀a, ?_⟩
      have h1 : z' ∈ sublComp B L (max c ((L z + a) / 2)) v :=
        sublComp_mono (le_max_left _ _) hz'c
      have h2 : z' ∈ sublComp B L (max c ((L z + a) / 2)) z :=
        sublComp_mono (le_max_right _ _) hz'
      rw [sublComp_eq_of_common h1 h2]
      exact mem_sublComp_self ⟨hzS.1, lt_of_lt_of_le hzc₀.2 (le_max_right _ _)⟩
    · rintro ⟨c, hc, hzc⟩
      refine ⟨max c ((L z + a) / 2), max_lt hc hc₀a, ?_⟩
      have h1 : z ∈ sublComp B L (max c ((L z + a) / 2)) v :=
        sublComp_mono (le_max_left _ _) hzc
      have h2 : z' ∈ sublComp B L (max c ((L z + a) / 2)) z :=
        sublComp_mono (le_max_right _ _) hz'
      rw [← sublComp_eq_of_mem h1]
      exact h2
  have hvW : v ∈ W := ⟨(L v + a) / 2, by linarith [hv.2],
    mem_sublComp_self ⟨hv.1, by linarith [hv.2]⟩⟩
  have := preconn_eq_of_eventually_eq sublComp_preconn sublComp_subset_B
    (g := fun z => z ∈ W) key (mem_sublComp_self hv) hw
  exact (show w ∈ W from this ▸ hvW)

end Sublevel
