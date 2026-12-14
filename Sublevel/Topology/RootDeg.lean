import Sublevel.Degree

/-!
# Degrees of isolated root sets and Lemma S

For a continuous map `g` and a reference set `Ω₀`, an open `N ⊆ Ω₀` isolates
a set `Z` of zeros of `g` when `Z ⊆ N` and every zero of `g` on the closure of
`N` lies in `Z`. The degree of `g` on such an `N` does not depend on `N`
(excision), and `rootDeg` records it. Lemma S of Section 3 says that this
degree is locally constant in the parameter for root sets cut out by an open
condition on `(D, z)`.
-/

namespace Sublevel

open Set Filter Topology Metric

variable {n : ℕ}

/-- `N` isolates the zero set `Z` of `g` inside `Ω₀`. -/
def Isolates (Ω₀ : Set (E n)) (g : E n → E n) (Z N : Set (E n)) : Prop :=
  IsOpen N ∧ N ⊆ Ω₀ ∧ Z ⊆ N ∧ ∀ z ∈ closure N, g z = 0 → z ∈ Z

open Classical in
/-- The degree of an isolated set of zeros (zero if it is not isolated). -/
noncomputable def rootDeg (deg : ModTwoDegree n) (Ω₀ : Set (E n)) (g : E n → E n)
    (Z : Set (E n)) : ZMod 2 :=
  if hN : ∃ N, Isolates Ω₀ g Z N then deg.deg g hN.choose else 0

variable {deg : ModTwoDegree n}

theorem deg_empty (g : E n → E n) : deg.deg g ∅ = 0 := by
  have h := deg.additivity g ∅ ∅ ∅ isOpen_empty Bornology.isBounded_empty
    (by simp) isOpen_empty isOpen_empty subset_rfl subset_rfl (disjoint_empty _) (by simp)
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  calc deg.deg g ∅ = deg.deg g ∅ + deg.deg g ∅ := h
    _ = 0 := h2 _

variable {Ω₀ : Set (E n)} {g : E n → E n}

theorem deg_excise (hΩ : Bornology.IsBounded Ω₀) (hg : Continuous g) {Z N N' : Set (E n)}
    (hN : Isolates Ω₀ g Z N) (hN' : IsOpen N') (hN'N : N' ⊆ N) (hZ : Z ⊆ N') :
    deg.deg g N = deg.deg g N' := by
  have := deg.additivity g N N' ∅ hN.1 (hΩ.subset hN.2.1) hg.continuousOn hN' isOpen_empty
    hN'N (empty_subset _) (disjoint_empty _)
    (fun z hz hgz => Or.inl (hZ (hN.2.2.2 z hz hgz)))
  rw [this, deg_empty, add_zero]

theorem deg_eq_of_isolates (hΩ : Bornology.IsBounded Ω₀) (hg : Continuous g)
    {Z N₁ N₂ : Set (E n)} (h₁ : Isolates Ω₀ g Z N₁) (h₂ : Isolates Ω₀ g Z N₂) :
    deg.deg g N₁ = deg.deg g N₂ := by
  rw [deg_excise hΩ hg h₁ (h₁.1.inter h₂.1) inter_subset_left
      (subset_inter h₁.2.2.1 h₂.2.2.1),
    deg_excise hΩ hg h₂ (h₁.1.inter h₂.1) inter_subset_right
      (subset_inter h₁.2.2.1 h₂.2.2.1)]

theorem rootDeg_eq (hΩ : Bornology.IsBounded Ω₀) (hg : Continuous g) {Z N : Set (E n)}
    (hN : Isolates Ω₀ g Z N) : rootDeg deg Ω₀ g Z = deg.deg g N := by
  have hex : ∃ N, Isolates Ω₀ g Z N := ⟨N, hN⟩
  rw [rootDeg, dif_pos hex]
  exact deg_eq_of_isolates hΩ hg hex.choose_spec hN

theorem rootDeg_empty (hΩ : Bornology.IsBounded Ω₀) (hg : Continuous g) :
    rootDeg deg Ω₀ g ∅ = 0 := by
  have hI : Isolates Ω₀ g ∅ ∅ := ⟨isOpen_empty, empty_subset _, subset_rfl, by simp⟩
  rw [rootDeg_eq hΩ hg hI, deg_empty]

theorem rootDeg_union (hΩ : Bornology.IsBounded Ω₀) (hg : Continuous g)
    {Z₁ Z₂ N₁ N₂ : Set (E n)} (hZ₁ : ∀ z ∈ Z₁, g z = 0) (hZ₂ : ∀ z ∈ Z₂, g z = 0)
    (hd : Disjoint Z₁ Z₂) (h₁ : Isolates Ω₀ g Z₁ N₁) (h₂ : Isolates Ω₀ g Z₂ N₂) :
    rootDeg deg Ω₀ g (Z₁ ∪ Z₂) = rootDeg deg Ω₀ g Z₁ + rootDeg deg Ω₀ g Z₂ := by
  have o₁ : IsOpen (N₁ \ closure N₂) := h₁.1.sdiff isClosed_closure
  have o₂ : IsOpen (N₂ \ closure N₁) := h₂.1.sdiff isClosed_closure
  have s₁ : Z₁ ⊆ N₁ \ closure N₂ := fun z hz =>
    ⟨h₁.2.2.1 hz, fun hc => disjoint_left.1 hd hz (h₂.2.2.2 z hc (hZ₁ z hz))⟩
  have s₂ : Z₂ ⊆ N₂ \ closure N₁ := fun z hz =>
    ⟨h₂.2.2.1 hz, fun hc => disjoint_left.1 hd (h₁.2.2.2 z hc (hZ₂ z hz)) hz⟩
  have i₁ : Isolates Ω₀ g Z₁ (N₁ \ closure N₂) :=
    ⟨o₁, sdiff_subset.trans h₁.2.1, s₁,
      fun z hz hgz => h₁.2.2.2 z (closure_mono sdiff_subset hz) hgz⟩
  have i₂ : Isolates Ω₀ g Z₂ (N₂ \ closure N₁) :=
    ⟨o₂, sdiff_subset.trans h₂.2.1, s₂,
      fun z hz hgz => h₂.2.2.2 z (closure_mono sdiff_subset hz) hgz⟩
  have dj : Disjoint (N₁ \ closure N₂) (N₂ \ closure N₁) :=
    disjoint_left.2 fun z hz₁ hz₂ => hz₂.2 (subset_closure hz₁.1)
  have iu : Isolates Ω₀ g (Z₁ ∪ Z₂) ((N₁ \ closure N₂) ∪ (N₂ \ closure N₁)) := by
    refine ⟨o₁.union o₂, union_subset i₁.2.1 i₂.2.1, union_subset_union s₁ s₂, ?_⟩
    intro z hz hgz
    rw [closure_union] at hz
    rcases hz with hz | hz
    · exact Or.inl (i₁.2.2.2 z hz hgz)
    · exact Or.inr (i₂.2.2.2 z hz hgz)
  rw [rootDeg_eq hΩ hg iu, rootDeg_eq hΩ hg i₁, rootDeg_eq hΩ hg i₂]
  exact deg.additivity g _ _ _ iu.1 (hΩ.subset iu.2.1) hg.continuousOn o₁ o₂
    subset_union_left subset_union_right dj (fun z hz hgz => iu.2.2.1 (iu.2.2.2 z hz hgz))

/-- Roots over a compact set persist into any open neighbourhood for nearby
parameters. -/
theorem eventually_forall_roots {f : E n → E n → E n} (hf : Continuous (Function.uncurry f))
    {K : Set (E n)} (hK : IsCompact K) {Q : Set (E n × E n)} (hQ : IsOpen Q) {D₀ : E n}
    (h₀ : ∀ z ∈ K, f D₀ z = 0 → (D₀, z) ∈ Q) :
    ∀ᶠ D in 𝓝 D₀, ∀ z ∈ K, f D z = 0 → (D, z) ∈ Q := by
  refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
  have hopen : IsOpen (Q ∪ {p : E n × E n | Function.uncurry f p ≠ 0}) :=
    hQ.union (isOpen_ne_fun hf continuous_const)
  have hmem : (D₀, z) ∈ Q ∪ {p : E n × E n | Function.uncurry f p ≠ 0} := by
    by_cases h0 : f D₀ z = 0
    · exact Or.inl (h₀ z hz h0)
    · exact Or.inr h0
  filter_upwards [hopen.mem_nhds hmem] with p hp hp0
  rcases hp with hp | hp
  · exact hp
  · exact absurd hp0 hp

/-- **Lemma S.** Let the roots of `f D` for `D ∈ B` lie in a compact `K ⊆ Ω₀`.
If every root at `D₀` lies in the open set `M` or the open set `M'`, and near
`D₀` no root lies in both, then near `D₀` the roots in `M` stay isolated and
their degree is constant. -/
theorem lemmaS {B K : Set (E n)} (hB : Convex ℝ B) (hΩo : IsOpen Ω₀)
    (hΩ : Bornology.IsBounded Ω₀) (hK : IsCompact K) (hKΩ : K ⊆ Ω₀)
    {f : E n → E n → E n} (hf : Continuous (Function.uncurry f))
    (hroots : ∀ D ∈ B, ∀ z, f D z = 0 → z ∈ K) {D₀ : E n} (hD₀ : D₀ ∈ B)
    {M M' : Set (E n × E n)} (hM : IsOpen M) (hM' : IsOpen M')
    (hdisj : ∀ᶠ D in 𝓝[B] D₀, ∀ z, f D z = 0 → (D, z) ∈ M → (D, z) ∉ M')
    (hcov : ∀ z, f D₀ z = 0 → (D₀, z) ∈ M ∨ (D₀, z) ∈ M') :
    ∀ᶠ D in 𝓝[B] D₀, (∃ N, Isolates Ω₀ (f D) {z | f D z = 0 ∧ (D, z) ∈ M} N) ∧
      rootDeg deg Ω₀ (f D) {z | f D z = 0 ∧ (D, z) ∈ M} =
        rootDeg deg Ω₀ (f D₀) {z | f D₀ z = 0 ∧ (D₀, z) ∈ M} := by
  have hcont : ∀ D, Continuous (f D) := fun D => hf.uncurry_left D
  have hd₀ := hdisj.self_of_nhdsWithin hD₀
  have hsl : ∀ {W : Set (E n × E n)}, IsOpen W → IsOpen {z : E n | (D₀, z) ∈ W} :=
    fun hW => hW.preimage (continuous_const.prodMk continuous_id)
  have hR : IsClosed {z : E n | f D₀ z = 0} := isClosed_eq (hcont D₀) continuous_const
  have hG₀c : IsClosed {z | f D₀ z = 0 ∧ (D₀, z) ∈ M} := by
    have : {z | f D₀ z = 0 ∧ (D₀, z) ∈ M} = {z | f D₀ z = 0} \ {z | (D₀, z) ∈ M'} := by
      ext z
      constructor
      · rintro ⟨h0, hm⟩
        exact ⟨h0, hd₀ z h0 hm⟩
      · rintro ⟨h0, hm'⟩
        exact ⟨h0, (hcov z h0).resolve_right hm'⟩
    rw [this]
    exact hR.sdiff (hsl hM')
  have hK₁c : IsClosed ({z : E n | f D₀ z = 0} \ {z | (D₀, z) ∈ M}) := hR.sdiff (hsl hM)
  have hG₀K : IsCompact {z | f D₀ z = 0 ∧ (D₀, z) ∈ M} :=
    hK.of_isClosed_subset hG₀c fun z hz => hroots D₀ hD₀ z hz.1
  have hGU : {z | f D₀ z = 0 ∧ (D₀, z) ∈ M} ⊆
      Ω₀ \ ({z : E n | f D₀ z = 0} \ {z | (D₀, z) ∈ M}) := fun z hz =>
    ⟨hKΩ (hroots D₀ hD₀ z hz.1), fun hc => hc.2 hz.2⟩
  obtain ⟨N, hNo, hGN, hNU, -⟩ :=
    exists_open_between_and_isCompact_closure hG₀K (hΩo.sdiff hK₁c) hGU
  have hNΩ : N ⊆ Ω₀ := (subset_closure.trans hNU).trans sdiff_subset
  let Q : Set (E n × E n) :=
    {p | p ∈ M ∧ p.2 ∈ N} ∪ {p | p ∈ M' ∧ p.2 ∈ (closure N)ᶜ}
  have hQ : IsOpen Q :=
    (hM.inter (hNo.preimage continuous_snd)).union
      (hM'.inter (isClosed_closure.isOpen_compl.preimage continuous_snd))
  have h₀Q : ∀ z ∈ K, f D₀ z = 0 → (D₀, z) ∈ Q := by
    intro z _ h0
    by_cases hm : (D₀, z) ∈ M
    · exact Or.inl ⟨hm, hGN ⟨h0, hm⟩⟩
    · exact Or.inr ⟨(hcov z h0).resolve_left hm, fun hc => (hNU hc).2 ⟨h0, hm⟩⟩
  have hev := eventually_forall_roots hf hK hQ h₀Q
  have hev' : ∀ᶠ D in 𝓝[B] D₀, D ∈ B ∧ (∀ z ∈ K, f D z = 0 → (D, z) ∈ Q) ∧
      (∀ z, f D z = 0 → (D, z) ∈ M → (D, z) ∉ M') :=
    Filter.Eventually.and (show ∀ᶠ D in 𝓝[B] D₀, D ∈ B from self_mem_nhdsWithin) ((hev.filter_mono nhdsWithin_le_nhds).and hdisj)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev'
  have key : ∀ D ∈ ball D₀ r ∩ B,
      Isolates Ω₀ (f D) {z | f D z = 0 ∧ (D, z) ∈ M} N := by
    intro D hD
    obtain ⟨hDB, hQD, hdD⟩ := hball hD
    refine ⟨hNo, hNΩ, ?_, ?_⟩
    · rintro z ⟨h0, hm⟩
      rcases hQD z (hroots D hDB z h0) h0 with hq | hq
      · exact hq.2
      · exact absurd hq.1 (hdD z h0 hm)
    · intro z hz h0
      rcases hQD z (hroots D hDB z h0) h0 with hq | hq
      · exact ⟨h0, hq.1⟩
      · exact absurd hz hq.2
  have hconv : Convex ℝ (ball D₀ r ∩ B) := (convex_ball D₀ r).inter hB
  have hD₀mem : D₀ ∈ ball D₀ r ∩ B := ⟨mem_ball_self hr, hD₀⟩
  filter_upwards [Metric.mem_nhdsWithin_iff.2 ⟨r, hr, subset_rfl⟩] with D hD
  refine ⟨⟨N, key D hD⟩, ?_⟩
  rw [rootDeg_eq hΩ (hcont D) (key D hD), rootDeg_eq hΩ (hcont D₀) (key D₀ hD₀mem)]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, D₀ + t • (D - D₀) ∈ ball D₀ r ∩ B :=
    fun t ht => hconv.add_smul_sub_mem hD₀mem hD ht
  have hHc : Continuous (fun p : ℝ × E n => Function.uncurry f (D₀ + p.1 • (D - D₀), p.2)) :=
    hf.comp ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
      continuous_snd)
  have hH := deg.homotopy (fun t z => f (D₀ + t • (D - D₀)) z) N hNo (hΩ.subset hNΩ)
    hHc.continuousOn (by
      intro t ht z hz h0
      have hk := key _ (hseg t ht)
      have hzN : z ∈ N := hk.2.2.1 (hk.2.2.2 z (frontier_subset_closure hz) h0)
      rw [hNo.frontier_eq] at hz
      exact hz.2 hzN)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hH
  exact hH.symm

end Sublevel
