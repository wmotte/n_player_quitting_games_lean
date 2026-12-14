import Sublevel.Period.Eval
import Sublevel.Period.MergeBn
import Sublevel.Period.Stationary

/-!
# One profile for many evaluations

Corollary "Uniformity" in Section 6.1 of
`paper/n_player_periodic_equilibria.tex`. Let `M > 0` bound every
within-player payoff difference, the empty outcome included, and let `k` be
a positive integer with `g = ε - B_n W/k > 0`. One independent profile of
period at most `k`, with every date reached, is an `ε`-equilibrium of the
original game and of every evaluation whose weights satisfy
`θ t ≤ g / (4M(k + 1))`.

Ingredients.

* `stagePay r ρ t = payoff r (trunc t ρ)`: the stage payoff at date `t` is
  the payoff of the profile that stops quitting after `t`.
* `abs_stagePay_sub_payoff_le`: the stage payoff at date `t` differs from
  the payoff by at most `M` times the probability of surviving date `t`.
  Weighted, the evaluation differs from the payoff by at most `M` times
  `sup θ` times the expected waiting time (`evalPay_near_payoff`).
* `abs_stagePay_sub_le`: two profiles, the second stopping for sure by
  date `c`, have stage payoffs within `2A` times the `ℓ¹` distance of their
  first `c` dates, uniformly in `t`. The coupling of Section 4 thus bounds
  the change of the whole payoff stream.
* `uniform_of_bounded`: the bounded periodic profile of Section 4 and the
  perturbation that makes every date reachable.
* `uniform_stationary`: perpetual waiting, or one player quitting alone at
  rate `1/(k + 1)`, when no pair `i ≠ j` has `r_i({j}) ≤ r_i({i})`.

Dates start at `0`, so the paper's `θ_t, t ≥ 1` are `θ (t - 1)` here.
`uniformity_of` works for any merging constant `B ≥ 1`; `uniformity_Bn`
is the paper's corollary with `B_n = 4 min(n, 4)` and `uniformity` the
version with `4n`.
-/

namespace Sublevel

open Finset Function Filter Topology Sublevel.Concrete

variable {n : ℕ}

namespace Sem

/-! ### Shifting and truncating profiles -/

/-- The profile `σ` from date `m` on. -/
def shift (m : ℕ) (σ : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ := fun j t ↦ σ j (t + m)

lemma valid_shift {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) (m : ℕ) : Valid (shift m σ) :=
  fun j t ↦ hσ j (t + m)

lemma drop1_shift (m : ℕ) (σ : Fin n → ℕ → ℝ) : drop1 (shift m σ) = shift (m + 1) σ := by
  funext j t
  simp only [drop1, shift]
  congr 1
  omega

lemma rates_shift_zero (m : ℕ) (σ : Fin n → ℕ → ℝ) : rates (shift m σ) 0 = rates σ m := by
  funext j
  simp [rates, shift]

lemma shift_zero (σ : Fin n → ℕ → ℝ) : shift 0 σ = σ := by
  funext j t
  simp [shift]

/-- The payoff splits at date `m` into the stops before `m` and the
continuation. -/
lemma payoff_split (r : Finset (Fin n) → E n) {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) (m : ℕ)
    (i : Fin n) :
    payoff r σ i = ∑ s ∈ range m, survTo σ s * stop r (rates σ s) i +
      survTo σ m * payoff r (shift m σ) i := by
  induction m with
  | zero => simp [survTo_zero, shift_zero]
  | succ m ih =>
    rw [ih, sum_range_succ, payoff_eq_out r (valid_shift hσ m), drop1_shift, out_eq_stop,
      survTo_succ, rates_shift_zero]
    ring

/-- The payoff of perpetual waiting. -/
lemma payoff_zero' (r : Finset (Fin n) → E n) (i : Fin n) :
    payoff r (0 : Fin n → ℕ → ℝ) i = r ∅ i := by
  have h0 : Valid (0 : Fin n → ℕ → ℝ) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  rw [payoff_normTab r h0, payoff_zero (normTab_solo r), ← normTab_affine]

/-- The profile `σ` up to date `t`, and no quitting afterwards. -/
def trunc (t : ℕ) (σ : Fin n → ℕ → ℝ) : Fin n → ℕ → ℝ := fun j s ↦ if s ≤ t then σ j s else 0

lemma valid_trunc {σ : Fin n → ℕ → ℝ} (hσ : Valid σ) (t : ℕ) : Valid (trunc t σ) := by
  intro j s
  unfold trunc
  split_ifs
  exacts [hσ j s, ⟨le_rfl, zero_le_one⟩]

lemma shift_trunc (t : ℕ) (σ : Fin n → ℕ → ℝ) : shift (t + 1) (trunc t σ) = 0 := by
  funext j s
  simp only [shift, trunc, Pi.zero_apply]
  rw [if_neg (by omega)]

lemma survTo_trunc {t m : ℕ} (σ : Fin n → ℕ → ℝ) (hm : m ≤ t + 1) :
    survTo (trunc t σ) m = survTo σ m := by
  refine prod_congr rfl fun s hs ↦ prod_congr rfl fun j _ ↦ ?_
  have : s ≤ t := by have := mem_range.1 hs; omega
  simp [trunc, this]

lemma rates_trunc {t s : ℕ} (σ : Fin n → ℕ → ℝ) (hs : s ≤ t) :
    rates (trunc t σ) s = rates σ s := by
  funext j
  simp [rates, trunc, hs]

lemma trunc_update_zero (t : ℕ) (i : Fin n) (τ : ℕ → ℝ) :
    trunc t (update (0 : Fin n → ℕ → ℝ) i τ) =
      update (0 : Fin n → ℕ → ℝ) i (fun s ↦ if s ≤ t then τ s else 0) := by
  funext j s
  by_cases hj : j = i
  · subst hj; simp [trunc]
  · simp [trunc, update_of_ne hj]

/-! ### Two profiles that agree late -/

/-- Payoffs of two profiles that agree from date `K` on differ by at most `2M`
times the `ℓ¹` distance of their first `K` dates. -/
lemma abs_payoff_sub_le_agree (r : Finset (Fin n) → E n) {σ σ' : Fin n → ℕ → ℝ}
    (hσ : Valid σ) (hσ' : Valid σ') {M : ℝ} (hM : ∀ S i, |r S i| ≤ M) (K : ℕ)
    (hag : ∀ j t, K ≤ t → σ j t = σ' j t) (i : Fin n) :
    |payoff r σ i - payoff r σ' i| ≤ 2 * M * ∑ t ∈ range K, ∑ j, |σ j t - σ' j t| := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅ i)
  induction K generalizing σ σ' with
  | zero =>
    have e : σ = σ' := by funext j t; exact hag j t (Nat.zero_le t)
    subst e
    simp
  | succ K ih =>
    have hp := isRate_rates hσ 0
    have hq := isRate_rates hσ' 0
    have ihK := ih (valid_drop1 hσ) (valid_drop1 hσ') fun j t ht ↦ hag j (t + 1) (by omega)
    have e1 : ∑ t ∈ range K, ∑ j, |drop1 σ j t - drop1 σ' j t| =
        ∑ t ∈ range K, ∑ j, |σ j (t + 1) - σ' j (t + 1)| := rfl
    have e2 : ∑ j, |rates σ 0 j - rates σ' 0 j| = ∑ j, |σ j 0 - σ' j 0| := rfl
    rw [e1] at ihK
    have hD := abs_payoff_le_of r (valid_drop1 hσ') (i := i) fun S ↦ hM S i
    have h1 := abs_out_sub_out_le r hp hq (payoff r (drop1 σ')) (fun S ↦ hM S i) hD
    rw [e2] at h1
    have h2 := out_sub r (rates σ 0) (payoff r (drop1 σ)) (payoff r (drop1 σ')) i
    unfold surv at h2
    have hs0 := prob_nonneg hp ∅
    have hs1 := prob_le_one hp ∅
    have h3 : prob (rates σ 0) ∅ * |payoff r (drop1 σ) i - payoff r (drop1 σ') i| ≤
        |payoff r (drop1 σ) i - payoff r (drop1 σ') i| :=
      mul_le_of_le_one_left (abs_nonneg _) hs1
    rw [payoff_eq_out r hσ, payoff_eq_out r hσ', sum_range_succ']
    calc _ ≤ |out r (rates σ 0) (payoff r (drop1 σ)) i -
            out r (rates σ 0) (payoff r (drop1 σ')) i| +
          |out r (rates σ 0) (payoff r (drop1 σ')) i -
            out r (rates σ' 0) (payoff r (drop1 σ')) i| := abs_sub_le _ _ _
      _ = prob (rates σ 0) ∅ * |payoff r (drop1 σ) i - payoff r (drop1 σ') i| +
          |out r (rates σ 0) (payoff r (drop1 σ')) i -
            out r (rates σ' 0) (payoff r (drop1 σ')) i| := by
          rw [h2, abs_mul, abs_of_nonneg hs0]
      _ ≤ _ := by rw [mul_add]; linarith

/-! ### Solo play -/

/-- Against perpetual waiting, a deviation earns a mixture of quitting alone
and waiting forever. -/
lemma payoff_solo_dev_le (r : Finset (Fin n) → E n) {i : Fin n} {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    payoff r (update (0 : Fin n → ℕ → ℝ) i τ) i ≤ max (r {i} i) (r ∅ i) := by
  have h0 : Valid (0 : Fin n → ℕ → ℝ) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hv := valid_update h0 hτ (i := i)
  rw [payoff_normTab r hv, payoff_wait_dev (normTab_solo r) hτ]
  have e := normTab_affine r ∅ i
  have hx0 := survInf_nonneg hv
  have hx1 := survInf_le_one hv
  set x := survInf (update (0 : Fin n → ℕ → ℝ) i τ)
  have e2 : scale r * (x * normTab r ∅ i) + r {i} i = r {i} i + x * (r ∅ i - r {i} i) := by
    rw [e]; ring
  rw [e2]
  rcases le_total (r {i} i) (r ∅ i) with h | h
  · have : x * (r ∅ i - r {i} i) ≤ r ∅ i - r {i} i := mul_le_of_le_one_left (by linarith) hx1
    linarith [le_max_right (r {i} i) (r ∅ i)]
  · have : x * (r ∅ i - r {i} i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith)
    linarith [le_max_left (r {i} i) (r ∅ i)]

/-- The profile in which only `j` quits, at the constant rate `u`. -/
def solo (j : Fin n) (u : ℝ) : Fin n → ℕ → ℝ := fun k _ ↦ update (0 : E n) j u k

lemma valid_solo (j : Fin n) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Valid (solo j u) :=
  fun k _ ↦ solo_isRate j h0 h1 k

lemma cons_solo (j : Fin n) (u : ℝ) : cons (update (0 : E n) j u) (solo j u) = solo j u := by
  funext k t; cases t <;> rfl

lemma update_solo_self (j : Fin n) (u : ℝ) (τ : ℕ → ℝ) :
    update (solo j u) j τ = update (0 : Fin n → ℕ → ℝ) j τ := by
  funext k t
  by_cases hk : k = j
  · subst hk; simp
  · simp [update_of_ne hk, solo]

/-- Everybody receives `r {j}` when only `j` quits, at a positive rate. -/
lemma payoff_solo (r : Finset (Fin n) → E n) (j : Fin n) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1)
    (k : Fin n) : payoff r (solo j u) k = r {j} k := by
  have hp := solo_isRate (n := n) j h0.le h1
  have e := payoff_cons r hp (valid_solo j h0.le h1) k
  rw [cons_solo, out_solo] at e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
  have h1 : u * (payoff r (solo j u) k - r {j} k) = 0 := by linarith
  have h2 := (mul_eq_zero.1 h1).resolve_left h0.ne'
  linarith

/-- An opponent of the sole quitter gains at most `u` times the tie premium. -/
lemma payoff_solo_other_le (r : Finset (Fin n) → E n) {i j : Fin n} (hij : i ≠ j)
    (hlt : r {i} i < r {j} i) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) {τ : ℕ → ℝ}
    (hτ : ∀ t, 0 ≤ τ t ∧ τ t ≤ 1) :
    payoff r (update (solo j u) i τ) i ≤ r {j} i + u * |r {i, j} i - r {j} i| := by
  have hsc : 0 < scale r :=
    (sub_pos.2 hlt).trans_le ((le_abs_self _).trans (le_scale r {j} i))
  set w := normTab r
  have hb : ∀ S i, |w S i| ≤ 1 := normTab_bound r hsc
  have hsolo : ∀ i, w {i} i = 0 := normTab_solo r
  have hp := solo_isRate (n := n) j h0.le h1.le
  have hv := valid_solo j h0.le h1.le
  have hZ := Zsup_cons hb hp hv i
  rw [cons_solo, quitPay_solo_other w hsolo hij u, waitPay_solo_other w hij u] at hZ
  have hwj : 0 < w {j} i := div_pos (sub_pos.2 hlt) hsc
  have hZle : Zsup w (solo j u) i ≤ w {j} i + u * |w {i, j} i - w {j} i| := by
    have ha : 0 ≤ u * |w {i, j} i - w {j} i| := mul_nonneg h0.le (abs_nonneg _)
    rcases le_total (u * w {i, j} i) (u * w {j} i + (1 - u) * Zsup w (solo j u) i) with h | h
    · rw [max_eq_right h] at hZ
      have h1 : u * (Zsup w (solo j u) i - w {j} i) = 0 := by linarith
      have h2 := (mul_eq_zero.1 h1).resolve_left h0.ne'
      linarith
    · rw [max_eq_left h] at hZ
      have hl := le_abs_self (w {i, j} i - w {j} i)
      nlinarith
  have hdev := (le_Zsup hb hv hτ).trans hZle
  rw [payoff_normTab r (valid_update hv hτ)]
  have e1 : scale r * w {j} i = r {j} i - r {i} i := by
    simp only [w, normTab]; field_simp
  have e2 : scale r * |w {i, j} i - w {j} i| = |r {i, j} i - r {j} i| := by
    have : w {i, j} i - w {j} i = (r {i, j} i - r {j} i) / scale r := by
      simp only [w, normTab]; ring
    rw [this, abs_div, abs_of_pos hsc]; field_simp
  have := mul_le_mul_of_nonneg_left hdev hsc.le
  nlinarith

/-- Survival when player `j` quits at rate `u` at every date. -/
lemma survTo_le_pow {ρ : Fin n → ℕ → ℝ} (hρ : Valid ρ) {j : Fin n} {u : ℝ}
    (hj : ∀ t, ρ j t = u) (t : ℕ) : survTo ρ t ≤ (1 - u) ^ t := by
  rw [survTo, show (1 - u) ^ t = ∏ _s ∈ range t, (1 - u) by simp]
  refine prod_le_prod (fun s _ ↦ prod_nonneg fun l _ ↦ sub_nonneg.2 (hρ l s).2) fun s _ ↦ ?_
  rw [← mul_prod_erase univ (fun l ↦ 1 - ρ l s) (mem_univ j), hj s]
  have h1 : ∏ l ∈ univ.erase j, (1 - ρ l s) ≤ 1 :=
    prod_le_one (fun l _ ↦ sub_nonneg.2 (hρ l s).2) fun l _ ↦ by linarith [(hρ l s).1]
  have h2 : 0 ≤ 1 - u := by rw [← hj s]; linarith [(hρ j s).2]
  exact mul_le_of_le_one_right h2 h1

end Sem

/-! ### Stage payoffs -/

lemma stagePay_apply (r : Finset (Fin n) → E n) (σ : Profile n) (t : ℕ) (i : Fin n) :
    stagePay r σ t i = ∑ s ∈ range (t + 1), Sem.survTo σ s * Sem.stop r (Sem.rates σ s) i +
      Sem.survTo σ (t + 1) * r ∅ i := by
  simp only [stagePay, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sem.stop,
    Finset.mul_sum]
  rfl

lemma stagePay_eq (r : Finset (Fin n) → E n) {σ : Profile n} (hσ : IsProfile σ) (t : ℕ)
    (i : Fin n) : stagePay r σ t i = Sem.payoff r (Sem.trunc t σ) i := by
  rw [Sem.payoff_split r (Sem.valid_trunc hσ t) (t + 1), Sem.shift_trunc, Sem.payoff_zero',
    stagePay_apply, Sem.survTo_trunc σ le_rfl]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have : s ≤ t := by have := mem_range.1 hs; omega
  rw [Sem.survTo_trunc σ (by omega), Sem.rates_trunc σ this]

/-- The stage payoff at date `t` against the payoff. -/
lemma abs_stagePay_sub_payoff_le (r : Finset (Fin n) → E n) {σ : Profile n}
    (hσ : IsProfile σ) {i : Fin n} {R : ℝ} (hR : ∀ S, |r S i - r ∅ i| ≤ R) (t : ℕ) :
    |stagePay r σ t i - payoff r σ i| ≤ R * Sem.survTo σ (t + 1) := by
  have hv : Sem.Valid σ := hσ
  rw [stagePay_apply, payoff_eq_sem, Sem.payoff_split r hv (t + 1)]
  have hs := Sem.survTo_nonneg hv (t + 1)
  have hsh := Sem.valid_shift hv (t + 1)
  have hlo := Sem.payoff_mono (fun _ _ ↦ r ∅ i - R) hsh (r' := r) (i := i)
    fun S ↦ by linarith [(abs_le.1 (hR S)).1]
  have hhi := Sem.payoff_mono r hsh (r' := fun _ _ ↦ r ∅ i + R) (i := i)
    fun S ↦ by linarith [(abs_le.1 (hR S)).2]
  rw [Sem.payoff_const (fun _ _ ↦ r ∅ i - R) hsh (i := i) (k := r ∅ i - R) fun _ ↦ rfl] at hlo
  rw [Sem.payoff_const (fun _ _ ↦ r ∅ i + R) hsh (i := i) (k := r ∅ i + R) fun _ ↦ rfl] at hhi
  have e : ∑ s ∈ range (t + 1), Sem.survTo σ s * Sem.stop r (Sem.rates σ s) i +
      Sem.survTo σ (t + 1) * r ∅ i -
      (∑ s ∈ range (t + 1), Sem.survTo σ s * Sem.stop r (Sem.rates σ s) i +
        Sem.survTo σ (t + 1) * Sem.payoff r (Sem.shift (t + 1) σ) i) =
      Sem.survTo σ (t + 1) * (r ∅ i - Sem.payoff r (Sem.shift (t + 1) σ) i) := by ring
  rw [e, abs_mul, abs_of_nonneg hs, mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hs

lemma abs_stagePay_le (r : Finset (Fin n) → E n) {σ : Profile n} (hσ : IsProfile σ) (t : ℕ)
    (i : Fin n) : |stagePay r σ t i| ≤ ∑ S, |r S i| := by
  rw [stagePay_eq r hσ]
  exact Sem.abs_payoff_le_of r (Sem.valid_trunc hσ t) fun S ↦
    single_le_sum (f := fun S ↦ |r S i|) (fun _ _ ↦ abs_nonneg _) (mem_univ S)

/-- Stage payoffs of two profiles, the second stopping for sure by date `c`,
differ by at most `2A` times the `ℓ¹` distance of their first `c` dates, at
every date. -/
lemma abs_stagePay_sub_le (r : Finset (Fin n) → E n) {ρ ρ' : Profile n} (hρ : IsProfile ρ)
    (hρ' : IsProfile ρ') {A : ℝ} (hA : ∀ S i, |r S i| ≤ A) {c : ℕ} (hc : Sem.survTo ρ' c = 0)
    (t : ℕ) (i : Fin n) :
    |stagePay r ρ t i - stagePay r ρ' t i| ≤
      2 * A * ∑ s ∈ range c, ∑ j, |ρ j s - ρ' j s| := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA ∅ i)
  have hv : Sem.Valid ρ := hρ
  have hv' : Sem.Valid ρ' := hρ'
  rw [stagePay_eq r hρ, stagePay_eq r hρ']
  by_cases htc : t + 1 ≤ c
  · have h := Sem.abs_payoff_sub_le_agree r (Sem.valid_trunc hv t) (Sem.valid_trunc hv' t) hA
      (t + 1) (fun j s hs ↦ by simp [Sem.trunc, show ¬ s ≤ t by omega]) i
    have e : ∑ s ∈ range (t + 1), ∑ j, |Sem.trunc t ρ j s - Sem.trunc t ρ' j s| =
        ∑ s ∈ range (t + 1), ∑ j, |ρ j s - ρ' j s| := by
      refine sum_congr rfl fun s hs ↦ ?_
      have : s ≤ t := by have := mem_range.1 hs; omega
      simp [Sem.trunc, this]
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 htc)
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  · have h := Sem.abs_payoff_sub_le r (Sem.valid_trunc hv' t) (Sem.valid_trunc hv t) hA c
      (by rw [Sem.survTo_trunc ρ' (by omega)]; exact hc) i
    rw [abs_sub_comm]
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun s hs ↦ sum_congr rfl fun j _ ↦ ?_
    have : s ≤ t := by have := mem_range.1 hs; omega
    simp [Sem.trunc, this, abs_sub_comm]

/-! ### Weighted means -/

lemma summable_eval (r : Finset (Fin n) → E n) {θ : ℕ → ℝ} (hθ : IsWeights θ) {σ : Profile n}
    (hσ : IsProfile σ) (i : Fin n) : Summable fun t ↦ θ t * stagePay r σ t i := by
  refine Summable.of_norm_bounded (hθ.2.summable.mul_right (∑ S, |r S i|)) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ.1 t)]
  exact mul_le_mul_of_nonneg_left (abs_stagePay_le r hσ t i) (hθ.1 t)

lemma tsum_weights_le {θ : ℕ → ℝ} (hθ : ∀ t, 0 ≤ θ t) {a b e : ℕ → ℝ}
    (ha : Summable fun t ↦ θ t * a t) (hb : Summable fun t ↦ θ t * b t)
    (he : Summable fun t ↦ θ t * e t) (h : ∀ t, a t ≤ b t + e t) :
    ∑' t, θ t * a t ≤ ∑' t, θ t * b t + ∑' t, θ t * e t := by
  rw [← Summable.tsum_add hb he]
  refine Summable.tsum_le_tsum (fun t ↦ ?_) ha (hb.add he)
  have := mul_le_mul_of_nonneg_left (h t) (hθ t)
  linarith [mul_add (θ t) (b t) (e t)]

lemma tsum_weights_const {θ : ℕ → ℝ} (hθ : IsWeights θ) (v : ℝ) : ∑' t, θ t * v = v := by
  rw [tsum_mul_right, hθ.2.tsum_eq, one_mul]

/-- Uniform closeness of the stage payoffs gives closeness of every weighted
mean. -/
lemma evalPay_le_of_stage (r : Finset (Fin n) → E n) {θ : ℕ → ℝ} (hθ : IsWeights θ)
    {ρ ρ' : Profile n} (hρ : IsProfile ρ) (hρ' : IsProfile ρ') {i : Fin n} {B : ℝ}
    (h : ∀ t, stagePay r ρ t i ≤ stagePay r ρ' t i + B) :
    evalPay r θ ρ i ≤ evalPay r θ ρ' i + B := by
  have := tsum_weights_le hθ.1 (summable_eval r hθ hρ i) (summable_eval r hθ hρ' i)
    (hθ.2.summable.mul_right B) (e := fun _ ↦ B) h
  rwa [tsum_weights_const hθ] at this

/-- The weighted mean against the payoff: the error is at most `R` times
`sup θ` times a bound on the expected waiting time. -/
lemma evalPay_near_payoff (r : Finset (Fin n) → E n) {θ : ℕ → ℝ} (hθ : IsWeights θ)
    {σ : Profile n} (hσ : IsProfile σ) {i : Fin n} {R : ℝ} (hR : ∀ S, |r S i - r ∅ i| ≤ R)
    {s : ℝ} (hs : ∀ t, θ t ≤ s) {b : ℕ → ℝ} {B : ℝ} (hb : HasSum b B)
    (hsb : ∀ t, Sem.survTo σ (t + 1) ≤ b t) :
    evalPay r θ σ i ≤ payoff r σ i + R * s * B ∧ payoff r σ i ≤ evalPay r θ σ i + R * s * B := by
  have hR0 : 0 ≤ R := by simpa using hR ∅
  have hb0 : ∀ t, 0 ≤ b t := fun t ↦ (Sem.survTo_nonneg hσ (t + 1)).trans (hsb t)
  have he : Summable fun t ↦ θ t * (R * b t) := by
    refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hθ.1 t) (mul_nonneg hR0 (hb0 t)))
      (fun t ↦ ?_) ((hb.summable.mul_left R).mul_left s)
    exact mul_le_mul_of_nonneg_right (hs t) (mul_nonneg hR0 (hb0 t))
  have hle : ∑' t, θ t * (R * b t) ≤ R * s * B := by
    calc ∑' t, θ t * (R * b t) ≤ ∑' t, s * (R * b t) :=
          Summable.tsum_le_tsum (fun t ↦ mul_le_mul_of_nonneg_right (hs t)
            (mul_nonneg hR0 (hb0 t))) he ((hb.summable.mul_left R).mul_left s)
      _ = R * s * B := by rw [tsum_mul_left, tsum_mul_left, hb.tsum_eq]; ring
  have hpt : ∀ t, |stagePay r σ t i - payoff r σ i| ≤ R * b t := fun t ↦
    (abs_stagePay_sub_payoff_le r hσ hR t).trans (mul_le_mul_of_nonneg_left (hsb t) hR0)
  have hc : Summable fun t ↦ θ t * payoff r σ i := hθ.2.summable.mul_right _
  constructor
  · have := tsum_weights_le hθ.1 (summable_eval r hθ hσ i) hc he
      (fun t ↦ by linarith [(abs_le.1 (hpt t)).2])
    rw [tsum_weights_const hθ] at this
    show ∑' t, θ t * stagePay r σ t i ≤ _
    linarith
  · have := tsum_weights_le hθ.1 hc (summable_eval r hθ hσ i) he
      (fun t ↦ by linarith [(abs_le.1 (hpt t)).1])
    rw [tsum_weights_const hθ] at this
    show _ ≤ ∑' t, θ t * stagePay r σ t i + _
    linarith

lemma evalPay_le_const (r : Finset (Fin n) → E n) {θ : ℕ → ℝ} (hθ : IsWeights θ)
    {ρ : Profile n} (hρ : IsProfile ρ) {i : Fin n} {v : ℝ} (h : ∀ t, stagePay r ρ t i ≤ v) :
    evalPay r θ ρ i ≤ v := by
  have := tsum_weights_le hθ.1 (summable_eval r hθ hρ i) (b := fun _ ↦ 0) (e := fun _ ↦ v)
    (by simp) (hθ.2.summable.mul_right v) (fun t ↦ by linarith [h t])
  simp only [mul_zero, tsum_zero, zero_add] at this
  rw [tsum_weights_const hθ v] at this
  exact this

open Dates Periodic

/-! ### The bounded case -/

/-- The bounded periodic profile of Section 4, made reachable, works for the
original game and for every evaluation with `θ t ≤ s`. -/
lemma uniform_of_bounded (r : Finset (Fin n) → E n) {c : ℕ} (hc : 0 < c) {σ' : Profile n}
    (hσ' : IsProfile σ') (hper : ∀ i t, σ' i (t + c) = σ' i t) (hone : ∀ j, σ' j (c - 1) = 1)
    (hn : ∀ i : Fin n, ∃ j, j ≠ i) {ε' ε M s : ℝ} (hR : ∀ i S, |r S i - r ∅ i| ≤ M)
    (heq : IsEpsEq r ε' σ') (hs0 : 0 ≤ s) (hlt : ε' + 2 * (M * s * ((c - 1 : ℕ) : ℝ)) < ε) :
    ∃ σ : Profile n, IsProfile σ ∧ (∀ i t, σ i (t + c) = σ i t) ∧
      (∀ i t, 0 < σ i t ∧ σ i t < 1) ∧ IsEpsEq r ε σ ∧
      ∀ θ, IsWeights θ → (∀ t, θ t ≤ s) → IsEpsEqEval r θ ε σ := by
  have hv' : Sem.Valid σ' := hσ'
  set ε₁ := ε' + 2 * (M * s * ((c - 1 : ℕ) : ℝ)) with hε₁
  -- Survival of a profile that stops for sure by date `c`.
  set b : ℕ → ℝ := fun t ↦ if t < c - 1 then 1 else 0 with hbdef
  have hb : HasSum b ((c - 1 : ℕ) : ℝ) := by
    have h : HasSum b (∑ t ∈ range (c - 1), b t) := hasSum_sum_of_ne_finset_zero fun t ht ↦ by
      simp only [mem_range] at ht; simp [b, ht]
    have e : ∑ t ∈ range (c - 1), b t = ((c - 1 : ℕ) : ℝ) := by
      rw [sum_congr rfl fun t ht ↦ if_pos (mem_range.1 ht)]; simp
    rwa [e] at h
  have hsb : ∀ ρ : Profile n, IsProfile ρ → Sem.survTo ρ c = 0 → ∀ t,
      Sem.survTo ρ (t + 1) ≤ b t := by
    intro ρ hρ hz t
    simp only [b]
    split_ifs with h
    · exact (Sem.survTo_anti hρ (Nat.zero_le _)).trans (Sem.survTo_zero ρ).le
    · exact (Sem.survTo_anti hρ (show c ≤ t + 1 by omega)).trans hz.le
  have hzdev : ∀ i (τ : ℕ → ℝ), Sem.survTo (Function.update σ' i τ) c = 0 := by
    intro i τ
    obtain ⟨j, hj⟩ := hn i
    exact survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega)
      (by rw [Function.update_of_ne hj]; exact hone j)
  have hz' : ∀ i : Fin n, Sem.survTo σ' c = 0 := fun i ↦ by
    obtain ⟨j, -⟩ := hn i
    exact survTo_eq_zero_of_one (j := j) (t := c - 1) (by omega) (hone j)
  have hM0 : ∀ i : Fin n, 0 ≤ M := fun i ↦ by simpa using hR i ∅
  have hε'₁ : ∀ i : Fin n, ε' ≤ ε₁ := fun i ↦ by
    have := hM0 i
    have : 0 ≤ M * s * ((c - 1 : ℕ) : ℝ) := by positivity
    linarith
  -- The perturbation of `reachable_of`.
  set A := bigM r
  have hA0 : 0 ≤ A := bigM_nonneg r
  set K : ℝ := 4 * A * c * n
  have hK0 : 0 ≤ K := by positivity
  set δ : ℝ := min 1 ((ε - ε₁) / (K + 1))
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hKδ : K * δ < ε - ε₁ := by
    have h1 : δ ≤ (ε - ε₁) / (K + 1) := min_le_right _ _
    have h2 : K * δ ≤ K * ((ε - ε₁) / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : K * ((ε - ε₁) / (K + 1)) < ε - ε₁ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  set σ : Profile n := fun j t ↦ δ / 2 + (1 - δ) * σ' j t with hσdef
  have hrange : ∀ j t, 0 < σ j t ∧ σ j t < 1 := by
    intro j t
    have a := (hσ' j t).1
    have b := (hσ' j t).2
    have c1 : 0 ≤ (1 - δ) * σ' j t := mul_nonneg (by linarith) a
    have c2 : (1 - δ) * σ' j t ≤ 1 - δ := by nlinarith
    simp only [σ]
    constructor <;> linarith
  have hv : Sem.Valid σ := fun j t ↦ ⟨(hrange j t).1.le, (hrange j t).2.le⟩
  have hdiff : ∀ j t, |σ j t - σ' j t| ≤ δ := by
    intro j t
    have a := (hσ' j t).1
    have b := (hσ' j t).2
    simp only [σ]
    rw [abs_le]
    constructor <;> nlinarith
  have hsum : ∀ ρ ρ' : Profile n, (∀ j t, |ρ j t - ρ' j t| ≤ δ) →
      2 * A * ∑ t ∈ range c, ∑ j, |ρ j t - ρ' j t| ≤ K * δ / 2 := by
    intro ρ ρ' h
    have : ∑ t ∈ range c, ∑ j, |ρ j t - ρ' j t| ≤ c * (n * δ) := by
      calc ∑ t ∈ range c, ∑ j, |ρ j t - ρ' j t| ≤ ∑ _t ∈ range c, ∑ _j : Fin n, δ :=
            sum_le_sum fun t _ ↦ sum_le_sum fun j _ ↦ h j t
        _ = c * (n * δ) := by simp
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * A)
    simp only [K]
    nlinarith
  have hdevdiff : ∀ i (τ : ℕ → ℝ) l t,
      |Function.update σ i τ l t - Function.update σ' i τ l t| ≤ δ := by
    intro i τ l t
    by_cases hl : l = i
    · subst hl; simp; exact hδ0.le
    · simp only [Function.update_of_ne hl]; exact hdiff l t
  refine ⟨σ, hv, fun i t ↦ by simp [σ, hper], hrange, ?_, ?_⟩
  · intro i τ hτ
    have hA := Sem.abs_payoff_sub_le r (Sem.valid_update hv' hτ (i := i))
      (Sem.valid_update hv hτ (i := i)) (le_bigM r) c (hzdev i τ) i
    have hB := Sem.abs_payoff_sub_le r hv' hv (le_bigM r) c (hz' i) i
    have hA' := hsum (Function.update σ' i τ) (Function.update σ i τ) fun l t ↦ by
      rw [abs_sub_comm]; exact hdevdiff i τ l t
    have hB' := hsum σ' σ fun l t ↦ by rw [abs_sub_comm]; exact hdiff l t
    have hd := heq i τ hτ
    rw [deviate, payoff_eq_sem, payoff_eq_sem] at hd
    rw [deviate, payoff_eq_sem, payoff_eq_sem]
    have a1 := (abs_le.1 (hA.trans hA')).1
    have b1 := (abs_le.1 (hB.trans hB')).2
    linarith [hε'₁ i]
  · intro θ hθ hs i τ hτ
    have hvd := Sem.valid_update hv hτ (i := i)
    have hvd' := Sem.valid_update hv' hτ (i := i)
    have hE1 := (evalPay_near_payoff r hθ hvd' (hR i) hs hb (hsb _ hvd' (hzdev i τ))).1
    have hE2 := (evalPay_near_payoff r hθ hσ' (hR i) hs hb (hsb _ hσ' (hz' i))).2
    have hd := heq i τ hτ
    rw [deviate] at hd
    have hP1 : evalPay r θ (Function.update σ i τ) i ≤
        evalPay r θ (Function.update σ' i τ) i + K * δ / 2 :=
      evalPay_le_of_stage r hθ hvd hvd' fun t ↦ by
        have h := (abs_stagePay_sub_le r hvd hvd' (le_bigM r) (hzdev i τ) t i).trans
          (hsum _ _ (hdevdiff i τ))
        linarith [(abs_le.1 h).2]
    have hP2 : evalPay r θ σ' i ≤ evalPay r θ σ i + K * δ / 2 :=
      evalPay_le_of_stage r hθ hσ' hv fun t ↦ by
        have h := (abs_stagePay_sub_le r hv hσ' (le_bigM r) (hz' i) t i).trans
          (hsum _ _ hdiff)
        linarith [(abs_le.1 h).1]
    rw [deviate]
    linarith

/-! ### The stationary case -/

/-- When no pair `i ≠ j` has `r_i({j}) ≤ r_i({i})`: perpetual waiting if it
is optimal, otherwise one player quitting alone at rate `1/(k + 1)`. -/
lemma uniform_stationary (r : Finset (Fin n) → E n) (hno : ∀ i j, j ≠ i → r {i} i < r {j} i)
    {W : ℝ} (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {M : ℝ}
    (hR : ∀ i S, |r S i - r ∅ i| ≤ M) {k : ℕ} (hk : 0 < k) {ε s : ℝ} (hs0 : 0 ≤ s)
    (hWM : ∀ _ : Fin n, W / (k + 1) + 2 * (M * s * k) ≤ ε) :
    ∃ σ : Profile n, IsProfile σ ∧ (∀ i t, σ i (t + 1) = σ i t) ∧ (∀ i t, σ i t < 1) ∧
      IsEpsEq r ε σ ∧ ∀ θ, IsWeights θ → (∀ t, θ t ≤ s) → IsEpsEqEval r θ ε σ := by
  have h0 : Sem.Valid (0 : Fin n → ℕ → ℝ) := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hW0 : ∀ i : Fin n, 0 ≤ W := fun i ↦ by
    have := hW i {i} {i} (singleton_ne_empty i) (singleton_ne_empty i); linarith
  have hM0 : ∀ i : Fin n, 0 ≤ M := fun i ↦ by simpa using hR i ∅
  have hMsk : ∀ i : Fin n, 0 ≤ M * s * k := fun i ↦ by have := hM0 i; positivity
  have hε : ∀ i : Fin n, W / (k + 1) + M * s * k ≤ ε := fun i ↦ by
    linarith [hWM i, hMsk i]
  have hε0 : ∀ i : Fin n, 0 ≤ ε := fun i ↦ by
    have : 0 ≤ W / (k + 1) := by have := hW0 i; positivity
    linarith [hε i, hMsk i]
  have htr : ∀ (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) → ∀ t s,
      0 ≤ (if s ≤ t then τ s else 0) ∧ (if s ≤ t then τ s else 0) ≤ 1 := by
    intro τ hτ t s
    split_ifs
    exacts [hτ s, ⟨le_rfl, zero_le_one⟩]
  by_cases hA : ∀ i, r {i} i ≤ r ∅ i
  · -- Perpetual waiting.
    have hstage0 : ∀ t i, stagePay r 0 t i = r ∅ i := by
      intro t i
      rw [stagePay_eq r h0]
      have : Sem.trunc t (0 : Fin n → ℕ → ℝ) = 0 := by funext j s; simp [Sem.trunc]
      rw [this, Sem.payoff_zero']
    have hdevle : ∀ i (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
        Sem.payoff r (Function.update 0 i τ) i ≤ r ∅ i :=
      fun i τ hτ ↦ (Sem.payoff_solo_dev_le r hτ).trans (max_le (hA i) le_rfl)
    refine ⟨0, h0, fun _ _ ↦ rfl, fun _ _ ↦ by simp, fun i τ hτ ↦ ?_, fun θ hθ hs i τ hτ ↦ ?_⟩
    · rw [deviate, payoff_eq_sem, payoff_eq_sem, Sem.payoff_zero']
      linarith [hdevle i τ hτ, hε0 i]
    · have hv := Sem.valid_update h0 hτ (i := i)
      have h1 : evalPay r θ (Function.update 0 i τ) i ≤ evalPay r θ 0 i + 0 := by
        refine evalPay_le_of_stage r hθ hv h0 fun t ↦ ?_
        rw [stagePay_eq r hv, hstage0, Sem.trunc_update_zero, add_zero]
        exact hdevle i _ (htr τ hτ t)
      rw [deviate]
      linarith [hε0 i]
  · push Not at hA
    obtain ⟨j, hj⟩ := hA
    set u : ℝ := 1 / (k + 1) with hudef
    have hu0 : 0 < u := by positivity
    have hu1 : u < 1 := by rw [hudef, div_lt_one (by linarith)]; linarith
    set σ : Profile n := Sem.solo j u with hσdef
    have hv : Sem.Valid σ := Sem.valid_solo j hu0.le hu1.le
    have hP : ∀ l, Sem.payoff r σ l = r {j} l := Sem.payoff_solo r j hu0 hu1.le
    have hgeo : HasSum (fun t : ℕ ↦ (1 - u) ^ (t + 1)) (k : ℝ) := by
      have h := (hasSum_geometric_of_lt_one (r := 1 - u) (by linarith) (by linarith)).mul_left
        (1 - u)
      have e : (1 - u) * (1 - (1 - u))⁻¹ = (k : ℝ) := by
        rw [sub_sub_cancel, hudef]; field_simp; ring
      rw [e] at h
      simp_rw [pow_succ']
      exact h
    have hnear : ∀ θ, IsWeights θ → (∀ t, θ t ≤ s) → ∀ ρ : Profile n, IsProfile ρ →
        (∀ t, ρ j t = u) → ∀ i, evalPay r θ ρ i ≤ payoff r ρ i + M * s * k ∧
          payoff r ρ i ≤ evalPay r θ ρ i + M * s * k :=
      fun θ hθ hs ρ hρ hρj i ↦ evalPay_near_payoff r hθ hρ (hR i) hs hgeo
        fun t ↦ Sem.survTo_le_pow hρ hρj (t + 1)
    have hσj : ∀ t, σ j t = u := fun t ↦ by simp [σ, Sem.solo]
    have hjmax : max (r {j} j) (r ∅ j) = r {j} j := max_eq_left hj.le
    have hopp : ∀ i, i ≠ j → ∀ (τ : ℕ → ℝ), (∀ t, 0 ≤ τ t ∧ τ t ≤ 1) →
        Sem.payoff r (Function.update σ i τ) i ≤ r {j} i + W / (k + 1) := by
      intro i hij τ hτ
      have h := Sem.payoff_solo_other_le r hij (hno i j (Ne.symm hij)) hu0 hu1 hτ
      have hb : |r {i, j} i - r {j} i| ≤ W := abs_le.2
        ⟨by linarith [hW i {j} {i, j} (singleton_ne_empty j) (insert_ne_empty i {j})],
          hW i {i, j} {j} (insert_ne_empty i {j}) (singleton_ne_empty j)⟩
      have e : u * W = W / (k + 1) := by rw [hudef]; ring
      have := mul_le_mul_of_nonneg_left hb hu0.le
      linarith
    refine ⟨σ, hv, fun _ _ ↦ rfl, fun l t ↦ ?_, fun i τ hτ ↦ ?_, fun θ hθ hs i τ hτ ↦ ?_⟩
    · by_cases hl : l = j
      · subst hl; simp [σ, Sem.solo, hu1]
      · simp [σ, Sem.solo, update_of_ne hl]
    · rw [deviate, payoff_eq_sem, payoff_eq_sem, hP]
      by_cases hij : i = j
      · subst hij
        rw [Sem.update_solo_self]
        have := Sem.payoff_solo_dev_le r hτ (i := i)
        rw [hjmax] at this
        linarith [hε0 i]
      · linarith [hopp i hij τ hτ, hε i, hMsk i]
    · have hvd := Sem.valid_update hv hτ (i := i)
      have hσnear := hnear θ hθ hs σ hv hσj i
      rw [payoff_eq_sem, hP] at hσnear
      rw [deviate]
      by_cases hij : i = j
      · subst hij
        have h1 : evalPay r θ (Function.update σ i τ) i ≤ r {i} i := by
          refine evalPay_le_const r hθ hvd fun t ↦ ?_
          rw [stagePay_eq r hvd, Sem.update_solo_self, Sem.trunc_update_zero]
          have := Sem.payoff_solo_dev_le r (htr τ hτ t) (i := i)
          rwa [hjmax] at this
        linarith [hε i, hσnear.2, hW0 i, show 0 ≤ W / (k + 1) by have := hW0 i; positivity]
      · have hρj : ∀ t, Function.update σ i τ j t = u := fun t ↦ by
          rw [Function.update_of_ne (Ne.symm hij)]; exact hσj t
        have h1 := (hnear θ hθ hs _ hvd hρj i).1
        rw [payoff_eq_sem] at h1
        linarith [hopp i hij τ hτ, hσnear.2, hWM i]

/-! ### The corollary -/

/-- Corollary "Uniformity" (Section 6.1) for a merging constant `B ≥ 1`. -/
theorem uniformity_of (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {W B : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W)
    (hm : MergeWith r (fun k ↦ B * W / (2 * k))) (hB : ∀ _ : Fin n, 1 ≤ B) {M : ℝ}
    (hM : ∀ i S S', r S i - r S' i ≤ M) (hM0 : 0 < M) {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : B * W / k < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ 0 < ℓ ∧ ℓ ≤ k ∧ (∀ i t, σ i (t + ℓ) = σ i t) ∧
      (∀ t, 0 < survTo σ t) ∧ IsEpsEq r ε σ ∧
      ∀ θ, IsWeights θ → (∀ t, θ t ≤ (ε - B * W / k) / (4 * M * (k + 1))) →
        IsEpsEqEval r θ ε σ := by
  set g := ε - B * W / k with hgdef
  have hg0 : 0 < g := by linarith
  set s := g / (4 * M * (k + 1)) with hsdef
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : 0 ≤ s := by positivity
  have hR : ∀ i S, |r S i - r ∅ i| ≤ M := fun i S ↦
    abs_le.2 ⟨by linarith [hM i ∅ S], hM i S ∅⟩
  have hMs : M * s * (k + 1) = g / 4 := by rw [hsdef]; field_simp
  have hMs0 : 0 < M * s := by
    rw [hsdef]; exact mul_pos hM0 (div_pos hg0 (by positivity))
  by_cases hpair : ∃ i j, j ≠ i ∧ r {j} i ≤ r {i} i
  · obtain ⟨i0, j0, hij0, hle⟩ := hpair
    have hn : ∀ i : Fin n, ∃ j, j ≠ i := fun i ↦
      if h : i = i0 then ⟨j0, h ▸ hij0⟩ else ⟨i0, Ne.symm h⟩
    obtain ⟨σ, hσ, ⟨T, hT⟩, heq⟩ :=
      exists_eps_eq_bounded deg r ⟨i0, j0, hij0, hle⟩ (g / 4) (by linarith)
    obtain ⟨c, hc0, hck, φ, rep, hlast, hpres, hdev⟩ :=
      hm hk (Nat.succ_pos T) (isLaws_lawsOf (N := T + 1) (σ := σ) hσ)
    obtain ⟨σ', hσ', hper, hone, heq'⟩ :=
      periodic_of_merge r hσ hT heq hn hc0 φ rep hlast hpres hdev
    have e2 : 2 * (B * W / (2 * k)) = B * W / k := by ring
    have hlt : g / 4 + 2 * (B * W / (2 * k)) + 2 * (M * s * ((c - 1 : ℕ) : ℝ)) < ε := by
      have hc1 : ((c - 1 : ℕ) : ℝ) < k + 1 := by
        have : c - 1 < k + 1 := by omega
        exact_mod_cast this
      have := mul_lt_mul_of_pos_left hc1 hMs0
      rw [e2]
      linarith
    obtain ⟨σ'', hσ'', hper'', hrange, heq'', hev⟩ :=
      uniform_of_bounded r hc0 hσ' hper hone hn hR heq' hs0 hlt
    refine ⟨σ'', c, hσ'', hc0, hck, hper'', fun t ↦ ?_, heq'', hev⟩
    exact prod_pos fun s _ ↦ prod_pos fun j _ ↦ by linarith [(hrange j s).2]
  · push Not at hpair
    have hWM : ∀ _ : Fin n, W / (k + 1) + 2 * (M * s * k) ≤ ε := by
      intro i
      have hW0 : 0 ≤ W := by
        have := hW i {i} {i} (singleton_ne_empty i) (singleton_ne_empty i); linarith
      have hB1 := hB i
      have h1 : W / (k + 1) ≤ B * W / k := by
        calc W / (k + 1) ≤ W / k := div_le_div_of_nonneg_left hW0 hkpos (by linarith)
          _ ≤ B * W / k := div_le_div_of_nonneg_right (by nlinarith) hkpos.le
      have h2 : M * s * k ≤ M * s * (k + 1) := by nlinarith
      linarith
    obtain ⟨σ, hσ, hst, hlt, heq, hev⟩ := uniform_stationary r hpair hW hR hk hs0 hWM
    refine ⟨σ, 1, hσ, one_pos, hk, hst, fun t ↦ ?_, heq, hev⟩
    exact prod_pos fun s _ ↦ prod_pos fun j _ ↦ by linarith [hlt j s]

lemma one_le_of_fin (i : Fin n) : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h ↦ (h ▸ i).elim0

/-- Corollary "Uniformity" (Section 6.1) with the paper's constant
`B_n = 4 min(n, 4)`: one independent profile of period at most `k`, with
every date reached, is an `ε`-equilibrium of the original game and of every
evaluation whose weights are at most `(ε - B_n W/k) / (4M(k + 1))`. -/
theorem uniformity_Bn (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {M : ℝ}
    (hM : ∀ i S S', r S i - r S' i ≤ M) (hM0 : 0 < M) {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : bconst n * W / k < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ 0 < ℓ ∧ ℓ ≤ k ∧ (∀ i t, σ i (t + ℓ) = σ i t) ∧
      (∀ t, 0 < survTo σ t) ∧ IsEpsEq r ε σ ∧
      ∀ θ, IsWeights θ → (∀ t, θ t ≤ (ε - bconst n * W / k) / (4 * M * (k + 1))) →
        IsEpsEqEval r θ ε σ :=
  uniformity_of deg r hW (mergeWith_Bn r hW) (fun i ↦ one_le_bconst (one_le_of_fin i)) hM hM0
    hk hg

/-- Corollary "Uniformity" with the constant `4n` of Section 4.2. -/
theorem uniformity (deg : ModTwoDegree n) (r : Finset (Fin n) → E n) {W : ℝ}
    (hW : ∀ i S S', S ≠ ∅ → S' ≠ ∅ → r S i - r S' i ≤ W) {M : ℝ}
    (hM : ∀ i S S', r S i - r S' i ≤ M) (hM0 : 0 < M) {ε : ℝ} {k : ℕ} (hk : 0 < k)
    (hg : 4 * n * W / k < ε) :
    ∃ σ : Profile n, ∃ ℓ : ℕ, IsProfile σ ∧ 0 < ℓ ∧ ℓ ≤ k ∧ (∀ i t, σ i (t + ℓ) = σ i t) ∧
      (∀ t, 0 < survTo σ t) ∧ IsEpsEq r ε σ ∧
      ∀ θ, IsWeights θ → (∀ t, θ t ≤ (ε - 4 * n * W / k) / (4 * M * (k + 1))) →
        IsEpsEqEval r θ ε σ :=
  uniformity_of deg r hW (mergeWith_4n r hW) (fun i ↦ by
    have : (1 : ℝ) ≤ n := by exact_mod_cast one_le_of_fin i
    linarith) hM hM0 hk hg

end Sublevel
