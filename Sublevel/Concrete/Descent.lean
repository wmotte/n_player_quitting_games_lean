import Sublevel.Concrete.Nash

/-!
# The box `B`, the function `L` and its strict decrease (Section 2)

`Bbox C` is the box `B`, `wt C D i = 3 + ‖D - R^i‖` the weight `w_i(D)`,
`gfun C e D x` the summand of `L` at a state `x = (c, Z) ∈ K`, and
`Lfun C e D` its minimum over `K`. `wt_out_le` is inequality (3),
`wt_strict` its strict form at an active Nash step (using (2)), and
`descent` the strict decrease `L(Y) < L(D)`.
-/

namespace Sublevel.Concrete

open Set Finset Function

variable {n : ℕ} (C : CoreData n)

/-! ### The box -/

/-- The interval `B_i`. -/
def Bi (i : Fin n) : Set ℝ := if C.a i ≤ 0 then Icc (-1) 1 else Icc (C.a i) 1

/-- The box `B`. -/
def Bbox : Set (E n) := Set.pi univ (Bi C)

lemma Bbox_compact : IsCompact (Bbox C) :=
  isCompact_univ_pi fun i ↦ by unfold Bi; split_ifs <;> exact isCompact_Icc

lemma Bbox_convex : Convex ℝ (Bbox C) :=
  convex_pi fun i _ ↦ by unfold Bi; split_ifs <;> exact convex_Icc _ _

variable {C}

lemma Bbox_abs {D : E n} (hD : D ∈ Bbox C) (i : Fin n) : |D i| ≤ 1 := by
  have h := hD i (mem_univ i)
  unfold Bi at h
  split_ifs at h with ha
  · exact abs_le.2 h
  · exact abs_le.2 ⟨by linarith [h.1], h.2⟩

lemma Bbox_floor {D : E n} (hD : D ∈ Bbox C) {i : Fin n} (ha : 0 < C.a i) : C.a i ≤ D i := by
  have h := hD i (mem_univ i)
  unfold Bi at h
  rw [if_neg (not_le.2 ha)] at h
  exact h.1

lemma mem_Bbox_of {D : E n} (h1 : ∀ i, |D i| ≤ 1) (h2 : ∀ i, 0 < C.a i → C.a i ≤ D i) :
    D ∈ Bbox C := fun i _ ↦ by
  unfold Bi
  split_ifs with ha
  · exact abs_le.1 (h1 i)
  · exact ⟨h2 i (not_le.1 ha), (abs_le.1 (h1 i)).2⟩

lemma R_mem {j : Fin n} (hj : C.a j ≤ 0) : C.r {j} ∈ Bbox C := by
  refine mem_Bbox_of (C.bound _) fun i ha ↦ ?_
  have hij : i ≠ j := by rintro rfl; linarith
  rcases le_max_iff.1 (C.floor_bound i j hij) with h | h
  · linarith
  · exact h

lemma norm_sub_le_two {x y : E n} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    ‖x - y‖ ≤ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have := abs_le.1 (hx i); have := abs_le.1 (hy i)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The function `L` -/

/-- The weight `w_i(D) = 3 + ‖D - R^i‖`. -/
def wt (D : E n) (i : Fin n) : ℝ := 3 + ‖D - C.r {i}‖

/-- One summand of `L`, at the state `x = (c, Z)`. -/
def term (e : ℝ) (D : E n) (x : E n × E n) (i : Fin n) : ℝ :=
  |x.1 i - D i| + wt (C := C) D i * max (x.2 i - D i - e) 0

/-- The function minimized over `K`. -/
def gfun (e : ℝ) (D : E n) (x : E n × E n) : ℝ := ∑ i, term (C := C) e D x i

variable (C) in
/-- The function `L` of Section 2. -/
noncomputable def Lfun (e : ℝ) (D : E n) : ℝ := sInf (gfun (C := C) e D '' C.K)

lemma wt_ge (D : E n) (i : Fin n) : 3 ≤ wt (C := C) D i := by
  unfold wt; linarith [norm_nonneg (D - C.r {i})]

lemma term_nonneg (e : ℝ) (D : E n) (x : E n × E n) (i : Fin n) : 0 ≤ term (C := C) e D x i :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by linarith [wt_ge (C := C) D i]) (le_max_right _ _))

lemma gfun_nonneg (e : ℝ) (D : E n) (x : E n × E n) : 0 ≤ gfun (C := C) e D x :=
  sum_nonneg fun i _ ↦ term_nonneg e D x i

lemma continuous_gfun (e : ℝ) : Continuous (uncurry (gfun (C := C) e)) := by
  have : uncurry (gfun (C := C) e) = fun y : E n × (E n × E n) ↦ ∑ i,
      (|y.2.1 i - y.1 i| + (3 + ‖y.1 - C.r {i}‖) * max (y.2.2 i - y.1 i - e) 0) := by
    funext y; rfl
  rw [this]
  fun_prop

lemma continuous_Lfun (e : ℝ) : Continuous (Lfun C e) :=
  IsCompact.continuous_sInf C.K_compact (continuous_gfun e)

lemma Lfun_le (e : ℝ) (D : E n) {x : E n × E n} (hx : x ∈ C.K) :
    Lfun C e D ≤ gfun (C := C) e D x :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact gfun_nonneg e D y⟩ (mem_image_of_mem _ hx)

lemma Lfun_attained (e : ℝ) (D : E n) : ∃ x ∈ C.K, Lfun C e D = gfun (C := C) e D x := by
  have hc : Continuous (gfun (C := C) e D) :=
    (continuous_gfun e).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x, hx, hmin⟩ := C.K_compact.exists_isMinOn C.K_nonempty hc.continuousOn
  refine ⟨x, hx, IsLeast.csInf_eq ⟨mem_image_of_mem _ hx, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact isMinOn_iff.1 hmin y hy

lemma term_ge_gap (e : ℝ) (D : E n) (x : E n × E n) (i : Fin n) :
    x.2 i - x.1 i - e ≤ |x.1 i - D i| + max (x.2 i - D i - e) 0 := by
  have h1 := neg_abs_le (x.1 i - D i)
  have h2 := le_max_left (x.2 i - D i - e) 0
  linarith

lemma gfun_ge (e : ℝ) (D : E n) {x : E n × E n} (hx : x ∈ C.K) : C.μ - e ≤ gfun (C := C) e D x := by
  obtain ⟨i, hi⟩ := C.gap x hx
  have h1 : C.μ - e ≤ term (C := C) e D x i := by
    have := term_ge_gap e D x i
    have hw := wt_ge (C := C) D i
    have hm := le_max_right (x.2 i - D i - e) 0
    unfold term
    nlinarith
  exact h1.trans (single_le_sum (fun j _ ↦ term_nonneg e D x j) (mem_univ i))

lemma Lfun_ge (e : ℝ) (D : E n) : C.μ - e ≤ Lfun C e D := by
  obtain ⟨x, hx, h⟩ := Lfun_attained (C := C) e D
  rw [h]; exact gfun_ge e D hx

/-! ### Inequality (3) -/

lemma dist_out_le {p : E n} (hp : IsRate p) (D : E n) (i : Fin n) :
    ‖out C.r p D - C.r {i}‖ ≤ surv p * ‖D - C.r {i}‖ + 2 * (1 - Uc p i) := by
  have hsum : out C.r p D - C.r {i} =
      ∑ S, prob p S • ((if S = ∅ then D else C.r S) - C.r {i}) := by
    rw [sum_congr rfl fun S _ ↦ smul_sub _ _ _, sum_sub_distrib, ← sum_smul, sum_prob, one_smul]
    rfl
  set d := ‖D - C.r {i}‖
  set b : Finset (Fin n) → ℝ := fun S ↦
    (2 - if S = {i} then 2 else 0) + if S = ∅ then d - 2 else 0 with hb
  have hbound : ∀ S, ‖(if S = ∅ then D else C.r S) - C.r {i}‖ ≤ b S := by
    intro S
    by_cases h0 : S = ∅
    · subst h0; simp [hb, d]
    · by_cases h1 : S = {i}
      · subst h1; simp [hb, h0]
      · simp only [hb, if_neg h0, if_neg h1, sub_zero, add_zero]
        exact norm_sub_le_two (C.bound S) (C.bound {i})
  have hval : ∑ S, prob p S * b S = surv p * d + 2 * (1 - Uc p i) := by
    simp only [hb, mul_add, mul_sub, mul_ite, mul_zero, sum_add_distrib, sum_sub_distrib,
      sum_ite_eq', Finset.mem_univ, if_true]
    rw [← sum_mul, sum_prob, prob_single, surv]
    have := surv_eq p i
    unfold surv at this
    rw [this]
    ring
  rw [hsum, ← hval]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (prob_nonneg hp S)]
  exact mul_le_mul_of_nonneg_left (hbound S) (prob_nonneg hp S)

/-- Inequality (3): `U_i w_i(Y) ≤ w_i(D) - m_i - h d_i(D)`. -/
lemma wt_out_le {p : E n} (hp : IsRate p) (D : E n) (i : Fin n) :
    Uc p i * wt (C := C) (out C.r p D) i ≤
      wt (C := C) D i - (1 - Uc p i) - (1 - surv p) * ‖D - C.r {i}‖ := by
  have hY := dist_out_le (C := C) hp D i
  have hU0 := Uc_nonneg hp i
  have hU1 := Uc_le_one hp i
  have hπ := surv_nonneg hp
  have hd := norm_nonneg (D - C.r {i})
  unfold wt
  have h1 : Uc p i * (3 + ‖out C.r p D - C.r {i}‖) ≤
      Uc p i * (3 + (surv p * ‖D - C.r {i}‖ + 2 * (1 - Uc p i))) :=
    mul_le_mul_of_nonneg_left (by linarith) hU0
  nlinarith [mul_nonneg (mul_nonneg hπ hd) (sub_nonneg.2 hU1), sq_nonneg (1 - Uc p i)]

/-- `U_i = 1` forces every opponent of `i` to wait. -/
lemma rate_eq_zero_of_Uc_eq_one {p : E n} (hp : IsRate p) {i : Fin n} (h : Uc p i = 1)
    {l : Fin n} (hl : l ≠ i) : p l = 0 := by
  unfold Uc prob at h
  rw [Finset.prod_empty, one_mul, prod_one_sub_update (by simp), sub_zero, one_mul] at h
  have hlmem : l ∈ (∅ : Finset (Fin n))ᶜ \ {i} := by simp [hl]
  rw [prod_split hlmem] at h
  have hle : ∏ k ∈ ((∅ : Finset (Fin n))ᶜ \ {i}) \ {l}, (1 - p k) ≤ 1 :=
    prod_le_one (fun k _ ↦ sub_nonneg.2 (hp k).2) (fun k _ ↦ by linarith [(hp k).1])
  have hnn : 0 ≤ ∏ k ∈ ((∅ : Finset (Fin n))ᶜ \ {i}) \ {l}, (1 - p k) :=
    prod_nonneg fun k _ ↦ sub_nonneg.2 (hp k).2
  have := (hp l).1
  have h1l := sub_nonneg.2 (hp l).2
  nlinarith

lemma surv_lt_one {p : E n} (hp : IsRate p) (h0 : p ≠ 0) : surv p < 1 := by
  obtain ⟨l, hl⟩ : ∃ l, 0 < p l := by
    by_contra hc
    push_neg at hc
    exact h0 (funext fun l ↦ le_antisymm (hc l) (hp l).1)
  rw [surv_eq p l]
  have := Uc_le_one hp l
  have := Uc_nonneg hp l
  nlinarith [(hp l).2]

/-- The strict form of (3) at an active Nash step, using inequality (2). -/
lemma wt_strict {D z : E n} (hD : D ∈ Bbox C) (hN : IsNash C.r D z) (hz0 : z ≠ 0) (i : Fin n) :
    Uc z i * wt (C := C) (out C.r z D) i < wt (C := C) D i := by
  have h3 := wt_out_le (C := C) hN.1 D i
  have hs := surv_lt_one hN.1 hz0
  have hU1 := Uc_le_one hN.1 i
  have hd := norm_nonneg (D - C.r {i})
  by_contra hge
  push_neg at hge
  have hU : Uc z i = 1 := by nlinarith
  have hd0 : ‖D - C.r {i}‖ = 0 := by
    by_contra hne
    have : 0 < ‖D - C.r {i}‖ := lt_of_le_of_ne hd (Ne.symm hne)
    nlinarith
  have hDR : D = C.r {i} := sub_eq_zero.1 (norm_eq_zero.1 hd0)
  have hzl : ∀ l, l ≠ i → z l = 0 := fun l hl ↦ rate_eq_zero_of_Uc_eq_one hN.1 hU hl
  set u := z i with hu
  have hzeq : z = update (0 : E n) i u := by
    funext l
    by_cases hl : l = i
    · subst hl; simp [hu]
    · simp [update_of_ne hl, hzl l hl]
  have hupos : 0 < u := by
    rcases lt_or_eq_of_le (hN.1 i).1 with h | h
    · exact h
    · exfalso; apply hz0; rw [hzeq, hu, ← h]; exact update_eq_self_iff.2 rfl
  have hlow : C.a i ≤ 0 := by
    by_contra hpos
    have := Bbox_floor hD (not_le.1 hpos)
    rw [hDR, C.solo i] at this
    linarith
  obtain ⟨k, hki, hk⟩ := C.low_ineq i hlow u ⟨hupos.le, (hN.1 i).2⟩
  have hq := (hN.2 k).2 (by rw [hzl k hki]; norm_num)
  rw [hzeq, quitPay_solo_other C.r C.solo hki, waitPay_solo_other C.r hki, hDR] at hq
  linarith

/-! ### Strict decrease -/

lemma zpart_le {Q W WZ Y U Zi Di e : ℝ} (hQ : Q - Y ≤ e) (hW : W ≤ Y)
    (hWZ : WZ - W = U * (Zi - Di)) (hU0 : 0 ≤ U) (hU1 : U ≤ 1) (he : 0 ≤ e) :
    max (max Q WZ - Y - e) 0 ≤ U * max (Zi - Di - e) 0 := by
  have hm := le_max_left (Zi - Di - e) 0
  have hm0 := le_max_right (Zi - Di - e) 0
  refine max_le ?_ (mul_nonneg hU0 hm0)
  rcases le_total Q WZ with h | h
  · rw [max_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left hm hU0]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg hU0 hm0]

lemma prepend_snd (p : E n) (x : E n × E n) (i : Fin n) :
    (prepend C.r p x).2 i = max (quitPay C.r p i) (waitPay C.r p x.2 i) := rfl

/-- Every positive term of `L` strictly decreases along an active Nash step. -/
lemma descent {e : ℝ} (he : 0 < e) (he' : e < C.μ) {D z : E n} (hD : D ∈ Bbox C)
    (hN : IsNash C.r D z) (hz0 : z ≠ 0) : Lfun C e (out C.r z D) < Lfun C e D := by
  obtain ⟨x, hx, hLx⟩ := Lfun_attained (C := C) e D
  have hx' := C.K_prepend x hx z hN.1
  set Y := out C.r z D with hY
  have hs := surv_lt_one hN.1 hz0
  have hs0 := surv_nonneg hN.1
  have hterm : ∀ i, term (C := C) e Y (prepend C.r z x) i ≤
      surv z * |x.1 i - D i| + (Uc z i * wt (C := C) Y i) * max (x.2 i - D i - e) 0 := by
    intro i
    unfold term
    have h1 : |(prepend C.r z x).1 i - Y i| = surv z * |x.1 i - D i| := by
      rw [hY, prepend_fst_sub, abs_mul, abs_of_nonneg hs0]
    have h2 := zpart_le (Q := quitPay C.r z i) (W := waitPay C.r z D i)
      (WZ := waitPay C.r z x.2 i) (Y := Y i) (by linarith [nash_quit_le C.r hN i])
      (nash_wait_le C.r hN i) (waitPay_sub C.r z x.2 D i) (Uc_nonneg hN.1 i)
      (Uc_le_one hN.1 i) he.le
    rw [h1, prepend_snd]
    have hw := wt_ge (C := C) Y i
    nlinarith
  calc Lfun C e Y ≤ gfun (C := C) e Y (prepend C.r z x) := Lfun_le e Y hx'
    _ < gfun (C := C) e D x := by
        refine sum_lt_sum (fun i _ ↦ ?_) ?_
        · refine (hterm i).trans ?_
          unfold term
          have hw := (wt_strict hD hN hz0 i).le
          have hm := le_max_right (x.2 i - D i - e) 0
          have ha := abs_nonneg (x.1 i - D i)
          nlinarith
        · obtain ⟨i, hi⟩ := C.gap x hx
          refine ⟨i, mem_univ i, (hterm i).trans_lt ?_⟩
          unfold term
          have hw := wt_strict hD hN hz0 i
          have hm := le_max_right (x.2 i - D i - e) 0
          have ha := abs_nonneg (x.1 i - D i)
          have hg := term_ge_gap e D x i
          rcases lt_or_eq_of_le ha with ha' | ha'
          · nlinarith
          · rw [← ha'] at hg ⊢
            have : 0 < max (x.2 i - D i - e) 0 := by linarith
            nlinarith
    _ = Lfun C e D := hLx.symm

/-- Nash outputs stay in the box. -/
lemma out_mem {D z : E n} (hD : D ∈ Bbox C) (hN : IsNash C.r D z) : out C.r z D ∈ Bbox C := by
  refine mem_Bbox_of (out_bound C.r hN.1 (Bbox_abs hD) C.bound) fun i ha ↦ ?_
  obtain ⟨x, hx, hxa⟩ := C.floor_attained i
  have h1 := C.floor_le _ (C.K_prepend x hx z hN.1) i
  rw [prepend_snd] at h1
  have h2 := waitPay_sub C.r z D x.2 i
  have h3 : 0 ≤ Uc z i * (D i - x.2 i) :=
    mul_nonneg (Uc_nonneg hN.1 i) (by rw [hxa]; linarith [Bbox_floor hD ha])
  have hq := nash_quit_le C.r hN i
  have hw := nash_wait_le C.r hN i
  rcases le_max_iff.1 h1 with h | h <;> linarith

end Sublevel.Concrete
