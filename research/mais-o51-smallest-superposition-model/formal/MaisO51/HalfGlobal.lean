import MaisO51.HalfLocal
import MaisO51.HalfSides
import MaisO51.HalfOuter

namespace MaisO51
noncomputable section
open Set

theorem half_equal_weights : ∀ z, Representative halfParams z → |z.w₁| = |z.w₂| := by
  apply half_shape_reduction
  intro i d h k T hd hd' ht hs hu hw
  have hg := winner_gap hd ht hw hs hu
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  cases i with
  | affine => exact not_le.mpr hg (affine_half_pos hd hd'.le hh k).le
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    exact not_le.mpr hg (mixed_half_pos hd hd' hh hk).le
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    obtain ⟨a,b,c⟩ := common_half_near hd hd'.le hh hk hg
    have hl := local_delta a hd' b c (half_coefficient hw)
    have hx : (h+k)/2 ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [b.1,b.2,c.1,c.2]
    have hz := half_diagonal hw hx
    obtain ⟨ha,hb⟩ := pair_stationary hd ht hw hs hu
    have he : pairGap .common d h k (1/3-loss halfParams (scalePoint (1/d) h k T)) = 0 := by
      rw [pairGap,ha,hb]
      ring
    rw [halfDelta,he,zero_sub] at hl
    exact not_le.mpr hl (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hz))

theorem half_global {h : ℝ} (hh : h ∈ Ioo (18/100:ℝ) (19/100)) (he : halfP h = 0) :
    MinimumAt halfParams (1/3-halfScore h/2400) ∧
    (∀ z, Winner halfParams z ↔ SameOrbit (halfPoint (halfScale h) h) z) ∧
    (winners halfParams).ncard = 2 := by
  have H := (half_global_iff hh he).mpr half_equal_weights
  obtain ⟨hr,hv,_⟩ := half_candidate_value hh he
  let x := halfPoint (halfScale h) h
  refine ⟨⟨x,(H x).mpr (Or.inl rfl),hv⟩,H,?_⟩
  have hw : winners halfParams = {x,flipWeights x} := by
    ext z
    exact H z
  rw [hw]
  apply Set.ncard_pair
  intro e
  have eq : Real.sqrt (halfScale h) = -Real.sqrt (halfScale h) := congrArg Config.w₁ e
  linarith [Real.sqrt_pos.mpr hr]

#print axioms half_equal_weights
#print axioms half_global

end
end MaisO51
