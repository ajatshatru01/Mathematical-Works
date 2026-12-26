import MaisO51.CoMidpoint

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_feasible {d h k c : ℝ} (hb : coBox d h k) :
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

theorem co_nonnegative {c : ℝ} (had : Admissible (coAt c)) (hm : MinimumAt (coAt c) (21/250))
    (d h k : ℝ) (hb : coBox d h k) : 0 ≤ coDisc c d h k := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hb.1.1
  have hc : 0 < shapeC (coAt c) (21/250) := by norm_num [shapeC,coAt,qVal]
  obtain ⟨hs,hu,hp⟩ := co_feasible (c:=c) hb
  let T := shapeB (coAt c) .common d h (d*k)/(2*shapeC (coAt c) (21/250))
  have ht : 0 < T := div_pos hp (by positivity)
  have e := shape_square had hd ht hs hu (21/250)
  have e1 : 2*shapeC (coAt c) (21/250)*T = shapeB (coAt c) .common d h (d*k) :=
    mul_div_cancel₀ _ (by positivity)
  rw [e1,sub_self,co_delta_eq hd] at e
  obtain ⟨z,hz,hv⟩ := hm
  have hl := sub_nonneg.mpr (hv.symm.le.trans (hz (scalePoint (1/d) h (d*k) T)))
  have hg := mul_nonneg (by positivity : 0 ≤ 4*shapeC (coAt c) (21/250)*d^2) (mul_nonneg (sq_nonneg T) hl)
  rw [e] at hg
  simpa using hg

#print axioms co_feasible
#print axioms co_nonnegative

end
end MaisO51
