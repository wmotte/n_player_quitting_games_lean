import Sublevel.Concrete.Descent

/-!
# The boundary estimate (Section 2)

`seg_bound` is the estimate `L(Y_s) ≤ (1 - k s) L(D) + 5 s D_j` along the
segment `Y_s = (1 - s) D + s R^j`, `0 ≤ s ≤ e/2`, which is the output of solo
play by the low player `j` at rate `s` (not necessarily a Nash step).
`boundary` assembles the path of the paper: the segment up to `s = e/2`,
then lowering coordinate `j` to zero, controlled by uniform continuity.
-/

namespace Sublevel.Concrete

open Set Finset Function Filter Topology

variable {n : ℕ} {C : CoreData n}

lemma exists_beta : ∃ β > 0, ∀ j, C.a j ≤ 0 → ∃ i, i ≠ j ∧ C.r {j} i ≤ -β := by
  have h : ∀ j, ∀ᶠ β in 𝓝[>] (0 : ℝ), (C.a j ≤ 0 → ∃ i, i ≠ j ∧ C.r {j} i ≤ -β) := by
    intro j
    by_cases hj : C.a j ≤ 0
    · obtain ⟨i, hij, hi⟩ := C.low_ineq j hj 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_mul] at hi
      have hev : ∀ᶠ β in 𝓝[>] (0 : ℝ), β < -C.r {j} i :=
        (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
      exact hev.mono fun β hβ _ ↦ ⟨i, hij, by linarith⟩
    · exact Filter.Eventually.of_forall fun β h ↦ absurd h hj
  obtain ⟨β, hβ, hβpos⟩ := ((Filter.eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨β, hβpos, hβ⟩

lemma dist_R_ge {β : ℝ} (hβ : ∀ j, C.a j ≤ 0 → ∃ i, i ≠ j ∧ C.r {j} i ≤ -β) {D : E n}
    (hD0 : ∀ i, 0 ≤ D i) {j : Fin n} (hj : C.a j ≤ 0) : β ≤ ‖D - C.r {j}‖ := by
  obtain ⟨i, -, hi⟩ := hβ j hj
  refine le_trans ?_ (norm_le_pi_norm (D - C.r {j}) i)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact le_trans (by linarith [hD0 i]) (le_abs_self _)

lemma solo_mem {D : E n} (hD : D ∈ Bbox C) {j : Fin n} (hj : C.a j ≤ 0) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : out C.r (update (0 : E n) j s) D ∈ Bbox C := by
  rw [out_solo]
  exact Bbox_convex C (R_mem hj) hD hs0 (by linarith) (by ring)

lemma solo_apply (j : Fin n) (s : ℝ) (D : E n) (i : Fin n) :
    out C.r (update (0 : E n) j s) D i = s * C.r {j} i + (1 - s) * D i := by
  rw [out_solo]; simp

lemma wt_le_five {D : E n} (hD : D ∈ Bbox C) (i : Fin n) : wt (C := C) D i ≤ 5 := by
  unfold wt; linarith [norm_sub_le_two (Bbox_abs hD) (C.bound {i})]

/-- The segment estimate: `L(Y_s) ≤ (1 - k s) L(D) + 5 s D_j` with `k = min(1, β)/5`. -/
lemma seg_bound {e β : ℝ} (he : 0 < e) (hβ0 : 0 < β)
    (hβ : ∀ j, C.a j ≤ 0 → ∃ i, i ≠ j ∧ C.r {j} i ≤ -β) {D : E n} (hD : D ∈ Bbox C)
    (hD0 : ∀ i, 0 ≤ D i) {j : Fin n} (hj : C.a j ≤ 0) {s : ℝ} (hs0 : 0 ≤ s) (hse : 2 * s ≤ e)
    (hs1 : s ≤ 1) :
    Lfun C e (out C.r (update (0 : E n) j s) D) ≤
      (1 - min 1 β / 5 * s) * Lfun C e D + 5 * s * D j := by
  set p : E n := update (0 : E n) j s with hp_def
  have hp : IsRate p := solo_isRate j hs0 hs1
  obtain ⟨x, hx, hLx⟩ := Lfun_attained (C := C) e D
  have hx' := C.K_prepend x hx p hp
  set Y := out C.r p D with hY_def
  set k0 := min 1 β with hk0_def
  have hk0 : 0 ≤ k0 := le_min zero_le_one hβ0.le
  have hk01 : k0 ≤ 1 := min_le_left _ _
  have hk0β : k0 ≤ β := min_le_right _ _
  have hsv : surv p = 1 - s := surv_solo j s
  have hYB : Y ∈ Bbox C := solo_mem hD hj hs0 hs1
  have hwY : ∀ i, wt (C := C) Y i ≤ 5 := wt_le_five hYB
  have hwD : ∀ i, wt (C := C) D i ≤ 5 := wt_le_five hD
  have h3 : ∀ i, Uc p i * wt (C := C) Y i ≤
      wt (C := C) D i - (1 - Uc p i) - (1 - surv p) * ‖D - C.r {i}‖ :=
    fun i ↦ wt_out_le (C := C) hp D i
  have hfst : ∀ i, |(prepend C.r p x).1 i - Y i| = (1 - s) * |x.1 i - D i| := by
    intro i
    rw [hY_def, prepend_fst_sub, abs_mul, hsv, abs_of_nonneg (by linarith)]
  have hterm : ∀ i, term (C := C) e Y (prepend C.r p x) i ≤
      (1 - k0 / 5 * s) * term (C := C) e D x i + (if i = j then 5 * s * D j else 0) := by
    intro i
    unfold term
    rw [hfst]
    set P := max (x.2 i - D i - e) 0 with hP_def
    have hP : 0 ≤ P := le_max_right _ _
    have hA := abs_nonneg (x.1 i - D i)
    have hwD0 := wt_ge (C := C) D i
    have hwY0 := wt_ge (C := C) Y i
    have hAk : (1 - s) * |x.1 i - D i| ≤ (1 - k0 / 5 * s) * |x.1 i - D i| :=
      mul_le_mul_of_nonneg_right (by nlinarith) hA
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      have hZ : (prepend C.r p x).2 i = max 0 (x.2 i) := by
        rw [prepend_snd, quitPay_solo_self C.r C.solo, waitPay_solo_self]
      have hYi : Y i = (1 - s) * D i := by rw [hY_def, solo_apply, C.solo]; ring
      have hT : max ((prepend C.r p x).2 i - Y i - e) 0 ≤ P + s * D i := by
        rw [hZ, hYi]
        have hDi := hD0 i
        refine max_le ?_ (by nlinarith)
        rcases le_total 0 (x.2 i) with h | h
        · rw [max_eq_right h]; nlinarith [le_max_left (x.2 i - D i - e) 0]
        · rw [max_eq_left h]; nlinarith
      have hwj : wt (C := C) Y i ≤ wt (C := C) D i - s * k0 := by
        have := h3 i
        rw [Uc_solo_self, hsv, one_mul] at this
        have hd := dist_R_ge hβ hD0 hj
        nlinarith
      have hT0 : 0 ≤ max ((prepend C.r p x).2 i - Y i - e) 0 := le_max_right _ _
      calc (1 - s) * |x.1 i - D i| + wt (C := C) Y i * max ((prepend C.r p x).2 i - Y i - e) 0
          ≤ (1 - s) * |x.1 i - D i| + wt (C := C) Y i * (P + s * D i) := by
            have := mul_le_mul_of_nonneg_left hT (by linarith : (0 : ℝ) ≤ wt (C := C) Y i)
            linarith
        _ ≤ (1 - k0 / 5 * s) * (|x.1 i - D i| + wt (C := C) D i * P) + 5 * s * D i := by
            have hDi := hD0 i
            have e1 : wt (C := C) Y i * P ≤ (wt (C := C) D i - s * k0) * P :=
              mul_le_mul_of_nonneg_right hwj hP
            have e2 : wt (C := C) Y i * (s * D i) ≤ 5 * (s * D i) :=
              mul_le_mul_of_nonneg_right (hwY i) (by positivity)
            have e3 : (wt (C := C) D i - s * k0) * P ≤ (1 - k0 / 5 * s) * (wt (C := C) D i * P) := by
              have : 0 ≤ s * k0 * P * (5 - wt (C := C) D i) :=
                mul_nonneg (by positivity) (by linarith [hwD i])
              nlinarith
            nlinarith
    · rw [if_neg hij, add_zero]
      have hpi : p i = 0 := by rw [hp_def, update_of_ne hij]; rfl
      have hUi : Uc p i = 1 - s := Uc_solo_other hij s
      have hYW : Y i = waitPay C.r p D i := by rw [hY_def, out_coord, hpi]; ring
      have hQ := quitPay_le C.r hp C.bound C.solo i
      have hW := waitPay_ge C.r hp C.bound D i
      rw [hUi] at hQ hW
      have hT := zpart_le (Q := quitPay C.r p i) (W := waitPay C.r p D i)
        (WZ := waitPay C.r p x.2 i) (Y := Y i)
        (by rw [hYW]; nlinarith [hD0 i]) hYW.ge (waitPay_sub C.r p x.2 D i)
        (Uc_nonneg hp i) (Uc_le_one hp i) he.le
      rw [← prepend_snd, hUi] at hT
      have hwi : (1 - s) * wt (C := C) Y i ≤ wt (C := C) D i - s := by
        have := h3 i
        rw [hUi, hsv] at this
        have hd := norm_nonneg (D - C.r {i})
        nlinarith
      calc (1 - s) * |x.1 i - D i| + wt (C := C) Y i * max ((prepend C.r p x).2 i - Y i - e) 0
          ≤ (1 - s) * |x.1 i - D i| + wt (C := C) Y i * ((1 - s) * P) := by
            have := mul_le_mul_of_nonneg_left hT (by linarith : (0 : ℝ) ≤ wt (C := C) Y i)
            linarith
        _ ≤ (1 - k0 / 5 * s) * (|x.1 i - D i| + wt (C := C) D i * P) := by
            have e1 : wt (C := C) Y i * ((1 - s) * P) ≤ (wt (C := C) D i - s) * P := by
              have := mul_le_mul_of_nonneg_right hwi hP
              linarith
            have e3 : (wt (C := C) D i - s) * P ≤ (1 - k0 / 5 * s) * (wt (C := C) D i * P) := by
              have : 0 ≤ s * P * (5 - k0 * wt (C := C) D i) :=
                mul_nonneg (by positivity) (by nlinarith [hwD i])
              nlinarith
            nlinarith
  calc Lfun C e Y ≤ gfun (C := C) e Y (prepend C.r p x) := Lfun_le e Y hx'
    _ ≤ ∑ i, ((1 - k0 / 5 * s) * term (C := C) e D x i + (if i = j then 5 * s * D j else 0)) :=
        sum_le_sum fun i _ ↦ hterm i
    _ = (1 - k0 / 5 * s) * Lfun C e D + 5 * s * D j := by
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq', if_pos (Finset.mem_univ j), hLx]
        rfl

lemma exists_eta {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
    ∃ η > 0, η < ρ ∧ 10 * η < K ∧ ∀ i, 0 < C.a i → η < C.a i := by
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ρ := (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < K / 10 :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, 0 < C.a i → η < C.a i := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    by_cases ha : 0 < C.a i
    · exact ((eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds).mono fun η h _ ↦ h
    · exact Filter.Eventually.of_forall fun η h ↦ absurd h ha
  obtain ⟨η, ⟨⟨hη1, hη2⟩, hη3⟩, hη0⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, hη1, by linarith, hη3⟩

/-- The boundary estimate of Section 2, in the form of `CoreHyp.boundary`. -/
theorem boundary {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (heμ : e < C.μ) :
    ∃ η > 0, ∃ δ > 0, ∀ D ∈ Bbox C, (∀ i, 0 ≤ D i) → (∃ i, D i ≤ η) →
      ∃ γ : ℝ → E n, ContinuousOn γ (Icc 0 1) ∧ γ 0 = D ∧
        (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Bbox C) ∧ (∃ i, γ 1 i ≤ 0) ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, Lfun C e (γ t) < Lfun C e D) ∧
        Lfun C e (γ 1) ≤ Lfun C e D - δ := by
  obtain ⟨β, hβ0, hβ⟩ := exists_beta (C := C)
  set k := min 1 β / 5 with hk_def
  have hk : 0 < k := by have : 0 < min 1 β := lt_min zero_lt_one hβ0; positivity
  set K := k * (C.μ - e) with hK_def
  have hK : 0 < K := mul_pos hk (by linarith)
  set δ := e * K / 8 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ, hρ, hUC⟩ := Metric.uniformContinuousOn_iff.1
    ((Bbox_compact C).uniformContinuousOn_of_continuous (continuous_Lfun (C := C) e).continuousOn) δ hδ
  obtain ⟨η, hη0, hηρ, hηK, hηa⟩ := exists_eta (C := C) hρ hK
  refine ⟨η, hη0, δ, hδ, fun D hD hD0 hDη ↦ ?_⟩
  obtain ⟨j, hjη⟩ := hDη
  have hj : C.a j ≤ 0 := by
    by_contra ha
    have := Bbox_floor hD (not_le.1 ha)
    linarith [hηa j (not_le.1 ha)]
  have hLD := Lfun_ge (C := C) e D
  -- the segment estimate in the form used below
  have hseg : ∀ s, 0 ≤ s → 2 * s ≤ e →
      Lfun C e (out C.r (update (0 : E n) j s) D) ≤ Lfun C e D - s * K / 2 := by
    intro s hs0 hse
    have h := seg_bound he hβ0 hβ hD hD0 hj hs0 hse (by linarith)
    rw [← hk_def] at h
    have : k * (C.μ - e) ≤ k * Lfun C e D := mul_le_mul_of_nonneg_left (by linarith) hk.le
    nlinarith
  set σ : ℝ → ℝ := fun t ↦ min (t * e) (e / 2) with hσ
  set φ : ℝ → Fin n → ℝ := fun t i ↦ if i = j then min 1 (2 - 2 * t) else 1 with hφ
  set γ : ℝ → E n := fun t i ↦ φ t i * (σ t * C.r {j} i + (1 - σ t) * D i) with hγ
  have hfirst : ∀ t, t ≤ 1 / 2 → γ t = out C.r (update (0 : E n) j (t * e)) D := by
    intro t ht
    funext i
    rw [solo_apply]
    have hσt : σ t = t * e := min_eq_left (by nlinarith)
    have hφt : φ t i = 1 := by
      simp only [hφ]; split_ifs
      · exact min_eq_left (by linarith)
      · rfl
    simp only [hγ, hσt, hφt, one_mul]
  set Ye := out C.r (update (0 : E n) j (e / 2)) D with hYe
  have hsecond : ∀ t, 1 / 2 ≤ t → γ t = fun i ↦ φ t i * Ye i := by
    intro t ht
    funext i
    rw [hYe, solo_apply]
    have hσt : σ t = e / 2 := min_eq_right (by nlinarith)
    simp only [hγ, hσt]
  have hYeB : Ye ∈ Bbox C := solo_mem hD hj (by linarith) (by linarith)
  have hYej : Ye j = (1 - e / 2) * D j := by rw [hYe, solo_apply, C.solo]; ring
  have hφ01 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ φ t j ∧ φ t j ≤ 1 := by
    intro t ht
    simp only [hφ, if_pos rfl]
    exact ⟨le_min zero_le_one (by linarith [ht.2]), min_le_left _ _⟩
  have hsecondB : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ t → γ t ∈ Bbox C := by
    intro t ht ht2
    rw [hsecond t ht2]
    intro i _
    by_cases hij : i = j
    · subst hij
      have hBj : Bi C i = Set.Icc (-1) 1 := by unfold Bi; rw [if_pos hj]
      rw [hBj]
      show φ t i * Ye i ∈ Set.Icc (-1) 1
      rw [hYej]
      obtain ⟨h0, h1⟩ := hφ01 t ht
      have hDj := hD0 i
      have hDj1 := (abs_le.1 (Bbox_abs hD i)).2
      have hq : 0 ≤ (1 - e / 2) * D i := by nlinarith
      have hq1 : (1 - e / 2) * D i ≤ 1 := by nlinarith
      constructor <;> nlinarith [mul_nonneg h0 hq, mul_le_mul h1 hq1 hq zero_le_one]
    · show φ t i * Ye i ∈ Bi C i
      simp only [hφ, if_neg hij, one_mul]
      exact hYeB i (mem_univ i)
  have hsecondL : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ t → Lfun C e (γ t) < Lfun C e D - δ := by
    intro t ht ht2
    have hdist : dist (γ t) Ye < ρ := by
      rw [dist_eq_norm, pi_norm_lt_iff hρ]
      intro i
      rw [hsecond t ht2, Pi.sub_apply, Real.norm_eq_abs]
      by_cases hij : i = j
      · subst hij
        rw [hYej]
        obtain ⟨h0, h1'⟩ := hφ01 t ht
        have hDj := hD0 i
        have hq : 0 ≤ (1 - e / 2) * D i := by nlinarith
        have h1 : |φ t i * ((1 - e / 2) * D i) - (1 - e / 2) * D i| ≤ D i := by
          rw [abs_le]
          constructor <;> nlinarith [mul_nonneg h0 hq, mul_nonneg (sub_nonneg.2 h1') hq]
        linarith
      · simp only [hφ, if_neg hij, one_mul, sub_self, abs_zero]; exact hρ
    have hU := hUC (γ t) (hsecondB t ht ht2) Ye hYeB hdist
    rw [Real.dist_eq] at hU
    have hYeL := hseg (e / 2) (by linarith) (by linarith)
    rw [← hYe] at hYeL
    have : Lfun C e (γ t) - Lfun C e Ye < δ := lt_of_le_of_lt (le_abs_self _) hU
    rw [hδ_def] at this ⊢
    nlinarith
  refine ⟨γ, ?_, ?_, ?_, ⟨j, ?_⟩, ?_, ?_⟩
  · refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
    have hσc : Continuous σ := (continuous_id.mul continuous_const).min continuous_const
    have hφc : Continuous fun t ↦ φ t i := by
      by_cases hij : i = j
      · simp only [hφ, if_pos hij]
        exact continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id))
      · simp only [hφ, if_neg hij]; exact continuous_const
    have h := hφc.mul ((hσc.mul (continuous_const (y := C.r {j} i))).add
      (((continuous_const (y := (1 : ℝ))).sub hσc).mul (continuous_const (y := D i))))
    exact h
  · rw [hfirst 0 (by norm_num), zero_mul, out_solo]; simp
  · intro t ht
    rcases le_total t (1 / 2) with h | h
    · rw [hfirst t h]; exact solo_mem hD hj (by nlinarith [ht.1]) (by nlinarith [ht.1])
    · exact hsecondB t ht h
  · rw [hsecond 1 (by norm_num)]; simp [hφ]
  · intro t ht
    rcases le_total t (1 / 2) with h | h
    · rw [hfirst t h]
      have := hseg (t * e) (by nlinarith [ht.1]) (by nlinarith)
      have : 0 < t * e * K / 2 := by have := ht.1; positivity
      linarith
    · have := hsecondL t ⟨ht.1.le, ht.2⟩ h
      linarith
  · exact (hsecondL 1 ⟨zero_le_one, le_rfl⟩ (by norm_num)).le

end Sublevel.Concrete
