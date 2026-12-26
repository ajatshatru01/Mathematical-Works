import MaisO51.FourLocate
import MaisO51.FourConvex

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem four_nonnegative {m : ℝ} (hm : MinimumAt fourP m)
    (hm' : m ∈ Icc (103/10000:ℝ) (10364756/1000000000))
    (d h k : ℝ) (hb : fourBox d h k) : 0 ≤ fourValue d h k m := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hb.1.1
  have hc : 0 < shapeC fourP m := by norm_num [shapeC,fourP,qVal]; linarith [hm'.2]
  obtain ⟨hs,hu,hp⟩ := four_feasible hb.1 hb.2.1 hb.2.2
  let T := shapeB fourP .mixed d h (d+(1-d)*k)/(2*shapeC fourP m)
  have ht : 0 < T := div_pos hp (by positivity)
  have e := shape_square four_domain.1 hd ht hs hu m
  have e1 : 2*shapeC fourP m*T = shapeB fourP .mixed d h (d+(1-d)*k) :=
    mul_div_cancel₀ _ (by positivity)
  rw [e1,sub_self,four_eq hd] at e
  obtain ⟨z,hz,hv⟩ := hm
  have hl := sub_nonneg.mpr (hv.symm.le.trans (hz (scalePoint (1/d) h (d+(1-d)*k) T)))
  have hg := mul_nonneg (by positivity : 0 ≤ 4*shapeC fourP m*d^2) (mul_nonneg (sq_nonneg T) hl)
  rw [e] at hg
  simpa using hg

theorem four_unique_rep : (representatives fourP).Subsingleton := by
  intro x hx y hy
  let m := loss fourP x
  have hm : MinimumAt fourP m := ⟨x,hx.1,rfl⟩
  obtain ⟨d,h,k,T,box,hx',hm',hn,hT⟩ := four_locate hx hm
  obtain ⟨a,b,c,U,box',hy',_,hn',hU⟩ := four_locate hy hm
  rw [four_eq (by linarith [box.1.1] : 0 < d)] at hn
  rw [four_eq (by linarith [box'.1.1] : 0 < a)] at hn'
  obtain ⟨rfl,rfl,rfl⟩ := fourUnique box box' hm' (four_nonnegative hm hm') hn hn'
  have hc : 0 < shapeC fourP m := by norm_num [shapeC,fourP,qVal]; linarith [hm'.2]
  have e : T = U := mul_left_cancel₀ (by positivity : 2*shapeC fourP m ≠ 0) (hT.trans hU.symm)
  subst U
  exact hx'.symm.trans hy'

theorem four_count : (winners fourQ).ncard = 2 := by
  have hp := four_domain.1
  have he : (winners fourQ).ncard = (winners fourP).ncard := four_fifths_point.2.2.2
  have ha : ¬ MinimumAt fourP (axisValue fourP.S fourP.I) := by
    rintro ⟨z,hz,hv⟩
    have hh := forward_trial hz
    rw [hv] at hh
    norm_num [fourP,axisValue,vVal,qVal,muVal] at hh
  have hf := winning_finiteness hp
  have hn := (ncard_le_one_iff hf.1).mpr (fun hx hy => four_unique_rep hx hy)
  have hl := (ncard_pos hf.2).mpr (show (winners fourP).Nonempty from winner_exists hp)
  rw [he,winner_count hp hf.1,AxisCount,if_neg ha]
  rw [winner_count hp hf.1,AxisCount,if_neg ha] at hl
  omega

#print axioms four_nonnegative
#print axioms four_unique_rep
#print axioms four_count

end
end MaisO51
