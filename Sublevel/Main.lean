import Sublevel.Concrete.Boundary
import Sublevel.Core

/-!
# The concrete data satisfy the hypotheses of Section 3

From the output `C : CoreData n` of Section 1 we build `CoreHyp n deg`:
the box `B`, the function `L` with `e = min(1, μ)/2`, the projected Nash
map and its outputs. `Sublevel.no_positive_minimum` then follows from
`Sublevel.no_core`.
-/

namespace Sublevel

variable {n : ℕ}

namespace Concrete

lemma e_pos (C : CoreData n) : 0 < min 1 C.μ / 2 := by
  have := lt_min zero_lt_one C.μ_pos; positivity

lemma e_le_one (C : CoreData n) : min 1 C.μ / 2 ≤ 1 := by
  have := min_le_left 1 C.μ; linarith

lemma e_lt_mu (C : CoreData n) : min 1 C.μ / 2 < C.μ := by
  have := min_le_right 1 C.μ; have := lt_min zero_lt_one C.μ_pos; linarith

lemma Ymap_of_root (C : CoreData n) {D z : E n} (hz : fmap C.r D z = 0) :
    Ymap C.r D z = out C.r z D := by
  unfold Ymap; rw [clamp_of_isRate (root_isRate C.r hz)]

/-- The hypotheses of Section 3 for the data of Section 1. -/
noncomputable def coreHyp (deg : ModTwoDegree n) (C : CoreData n) : CoreHyp n deg where
  B := Bbox C
  B_compact := Bbox_compact C
  B_convex := Bbox_convex C
  L := Lfun C (min 1 C.μ / 2)
  L_cont := (continuous_Lfun (C := C) _).continuousOn
  f := fmap C.r
  f_cont := continuous_fmap C.r
  Y := Ymap C.r
  Y_cont := continuous_Ymap C.r
  roots_cube := fun _ _ _ hz ↦ root_isRate C.r hz
  out_mem := fun _ hD _ hz ↦ by
    rw [Ymap_of_root C hz]; exact Concrete.out_mem hD (root_isNash C.r hz)
  total := fun D _ ↦ total_degree C.r deg D
  idle_out := Ymap_zero C.r
  idle_neg := fun D _ h ↦ Concrete.idle_neg C.r C.solo D h
  idle_id := fun D _ h ↦ Concrete.idle_id C.r C.solo D h
  descent := fun _ hD _ hz hz0 ↦ by
    rw [Ymap_of_root C hz]
    exact Concrete.descent (e_pos C) (e_lt_mu C) hD (root_isNash C.r hz) hz0
  T_nonempty := by
    obtain ⟨j, hj⟩ := C.low_exists
    exact ⟨C.r {j}, R_mem hj, j, by rw [C.solo]⟩
  boundary := Concrete.boundary (e_pos C) (e_le_one C) (e_lt_mu C)

end Concrete

/-- Sections 2 and 3: the data that Section 1 derives from `μ > 0` cannot exist. -/
theorem no_positive_minimum (deg : ModTwoDegree n) (C : CoreData n) : False :=
  no_core deg (Concrete.coreHyp deg C)

end Sublevel
