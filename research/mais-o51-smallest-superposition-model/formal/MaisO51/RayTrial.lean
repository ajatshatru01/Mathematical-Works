import MaisO51.RayRange

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def rayTrialBox (d h k : ℝ) := d ∈ Icc (1/2:ℝ) 1 ∧ h ∈ Icc (0:ℝ) 1 ∧ k ∈ Icc (0:ℝ) 1

def rayF (x d h k : ℝ) :=
  4*x*shapeA (coAt 0) .common d h (d*k) - (shapeB (coAt 0) .common d h (d*k))^2

theorem ray_feasible {d h k c : ℝ} (hb : rayTrialBox d h k) :
    closedChamber (weakCode .common) (1/d) (-1) (1-h) ∧
    closedChamber (weakCode .common) d (-1) (1-d*k) ∧
    0 < shapeB (coAt c) .common d h (d*k) := by
  obtain ⟨hd,hh,hk⟩ := hb
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hr : 1 ≤ 1/d := (le_div_iff₀ hp).mpr (by linarith [hd.2])
  have hl := mul_nonneg hp.le (show 0 ≤ k by linarith [hk.1])
  have hu : d*k ≤ d := mul_le_of_le_one_right hp.le (by linarith [hk.2])
  refine ⟨?_,?_,?_⟩
  · simp [closedChamber,closedSide,weakCode,← one_div]
    all_goals repeat' first | constructor | linarith [hh.1,hh.2]
  · simp [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith [hd.2]
  · have aux (x y : ℝ) (hx : 1/2 ≤ x) (hy : y ≤ 1) : 0 < chartB .common (3/5) x y := by
      simp only [chartB,commonB,affineB,rowVariance,offset]
      apply add_pos_of_pos_of_nonneg _ (by positivity)
      linarith
    exact add_pos (aux _ _ (by linarith : 1/2 ≤ 1/d) (by linarith [hh.2] : h ≤ 1))
      (mul_pos (by norm_num : (0:ℝ) < 9/10)
        (aux _ _ (by linarith [hd.1] : 1/2 ≤ d) (by linarith [hd.2] : d*k ≤ 1)))


theorem ray_disc_eq (l m d h k : ℝ) :
    shapeDisc (coAt l) .common d h (d*k) m =
    d^2*(rayF (rayC m) d h k + 8*rayC m*l) := by
  norm_num [shapeDisc,shapeA,shapeB,shapeC,qVal,rayC,rayF,coAt]
  ring_nf
  exact Or.inl trivial

theorem ray_trial {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    {d h k : ℝ} (hb : rayTrialBox d h k) : 0 ≤ rayF (rayC m) d h k + 8*rayC m*l := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hb.1.1
  have hc : 0 < shapeC (coAt l) m := by
    have h := (rayC_bounds hp hm).1
    unfold rayC at h
    norm_num [shapeC,coAt,qVal]
    linarith
  obtain ⟨hs,hu,hb'⟩ := ray_feasible (c:=l) hb
  let T := shapeB (coAt l) .common d h (d*k)/(2*shapeC (coAt l) m)
  have ht : 0 < T := div_pos hb' (by positivity)
  have e := shape_square hp hd ht hs hu m
  have e1 : 2*shapeC (coAt l) m*T = shapeB (coAt l) .common d h (d*k) :=
    mul_div_cancel₀ _ (by positivity)
  rw [e1,sub_self,ray_disc_eq] at e
  obtain ⟨z,hz,hv⟩ := hm
  have hl := sub_nonneg.mpr (hv.symm.le.trans (hz (scalePoint (1/d) h (d*k) T)))
  have hg := mul_nonneg (by positivity : 0 ≤ 4*shapeC (coAt l) m*d^2) (mul_nonneg (sq_nonneg T) hl)
  rw [e] at hg
  exact nonneg_of_mul_nonneg_right (by simpa using hg) (sq_pos_of_pos hd)

def rayCompare (p : Parameters) (scale : ℝ) (i : WeakKind) (d h k a b r x : ℝ) :=
  d^2*(4*(x/scale)*shapeA p i d h k - (shapeB p i d h k)^2 - rayF x a b r/scale^2)

theorem ray_interpolate {p : Parameters} {s d h k a b r x y z : ℝ} {i : WeakKind}
    (hy : y ∈ Icc x z)
    (hx : 0 < rayCompare p s i d h k a b r x)
    (hz : 0 < rayCompare p s i d h k a b r z) :
    0 < rayCompare p s i d h k a b r y := by
  rcases hy.1.eq_or_lt with he|he
  · rwa [← he]
  have hpos := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hy.2) hx.le)
    (mul_pos (sub_pos.mpr he) hz)
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hy.1.trans hy.2))
  convert hpos using 1
  unfold rayCompare rayF
  ring

#print axioms rayTrialBox
#print axioms rayF
#print axioms ray_feasible
#print axioms ray_disc_eq
#print axioms ray_trial
#print axioms rayCompare
#print axioms ray_interpolate

end
end MaisO51
