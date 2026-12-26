import MaisO51.SymmetricStationary

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem sym_scale_square {S l m x T : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hx : x ∈ Ioo (0:ℝ) 1) (ht : 0 < T) :
    let C := 2*qVal S/3-m
    C*(T^2*(loss ⟨S,1,l⟩ (scalePoint 1 x x T)-m)) =
      (C*T-symmetricB (qVal S) x)^2+symExcess (qVal S) C l x := by
  have hi : closedChamber (weakCode .common) 1 (-1) (1-x) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith [hx.1,hx.2]
  obtain ⟨a,b⟩ := chart_values hp.1.1 hp.1.2.1 one_ne_zero hi
  dsimp only
  rw [scale_identity hp one_pos ht]
  simp only [div_one,a,b]
  unfold symExcess symmetricA symmetricB
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,qVal]
  ring

theorem sym_C_positive {S l m : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hm : MinimumAt ⟨S,1,l⟩ m) : 0 < 2*qVal S/3-m := by
  obtain ⟨z,hz,rfl⟩ := hm
  have h := winner_sublevel hp hz
  have hq : 0 < qVal S := sub_pos.mpr hp.1.2.1
  norm_num [axisValue,vVal,muVal] at h
  nlinarith [sq_nonneg (qVal S)]

theorem sym_excess_nonnegative {S l m : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hm : MinimumAt ⟨S,1,l⟩ m) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ symExcess (qVal S) (2*qVal S/3-m) l x := by
  let C := 2*qVal S/3-m
  have hc : 0 < C := sym_C_positive hp hm
  have hq : 0 < qVal S := sub_pos.mpr hp.1.2.1
  have h1 : qVal S < 1 := sub_lt_self _ hp.1.1
  have hb : 0 < symmetricB (qVal S) x := by
    unfold symmetricB
    nlinarith [mul_pos hq (sub_pos.mpr hx.2),mul_pos hq (sub_pos.mpr h1),
      show 0 ≤ qVal S^2*x^4 by positivity]
  let T := symmetricB (qVal S) x/C
  have ht : 0 < T := div_pos hb hc
  obtain ⟨z,hz,hv⟩ := hm
  have h := mul_nonneg hc.le (mul_nonneg (sq_nonneg T)
    (sub_nonneg.mpr (hv.symm.le.trans (hz (scalePoint 1 x x T)))))
  have e : C*T = symmetricB (qVal S) x := mul_div_cancel₀ _ hc.ne'
  unfold C at h e
  rw [sym_scale_square hp hx ht,e,sub_self] at h
  simpa using h

theorem sym_rep_data {S l m : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hm : MinimumAt ⟨S,1,l⟩ m) {z : Config} (hz : z ∈ symmetricReps ⟨S,1,l⟩) :
    ∃ x T, x ∈ Ioo (0:ℝ) 1 ∧ scalePoint 1 x x T = z ∧
      (2*qVal S/3-m)*T = symmetricB (qVal S) x ∧
      symExcess (qVal S) (2*qVal S/3-m) l x = 0 := by
  obtain ⟨r,h,hr,hh,hz'⟩ := symmetric_representative hp hz.1 hz.2
  have he : scalePoint 1 (1-h) (1-h) (1/r) = halfPoint r h := by
    have hs := Real.sqrt_pos.mpr hr
    have eq : r / Real.sqrt r = Real.sqrt r := (div_eq_iff hs.ne').mpr
      (by rw [← sq,Real.sq_sqrt hr.le])
    simp [scalePoint,chartMap,halfPoint,neg_div,eq,mul_comm]
  have hx : 1-h ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hh.2,sub_lt_self _ hh.1⟩
  have e := sym_scale_square (m:=m) hp hx (one_div_pos.mpr hr)
  have hv := (winner_at_value hm).mp hz.1.1
  dsimp only at e
  rw [he,← hz',hv,sub_self,mul_zero,mul_zero] at e
  have h1 := sym_excess_nonnegative hp hm _ hx
  have h2 := sq_nonneg ((2*qVal S/3-m)*(1/r)-symmetricB (qVal S) (1-h))
  refine ⟨1-h,1/r,hx,he.trans hz'.symm,?_,by linarith only [h1,h2,e]⟩
  by_contra hn
  linarith only [e,h1,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

theorem symmetric_singleton {S l : ℝ} (hp : Admissible ⟨S,1,l⟩) :
    (symmetricReps ⟨S,1,l⟩).Subsingleton := by
  intro x hx y hy
  let m := loss ⟨S,1,l⟩ x
  have hm : MinimumAt ⟨S,1,l⟩ m := ⟨x,hx.1.1,rfl⟩
  have hc := sym_C_positive hp hm
  have hq : qVal S ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.1.2.1,sub_lt_self _ hp.1.1⟩
  obtain ⟨a,T,ha,hx',hT,ea⟩ := sym_rep_data hp hm hx
  obtain ⟨b,U,hb,hy',hU,eb⟩ := sym_rep_data hp hm hy
  have e := symExcess_unique hq (sym_excess_nonnegative hp hm) ha hb ea eb
  subst b
  have eu := mul_left_cancel₀ hc.ne' (hT.trans hU.symm)
  subst U
  exact hx'.symm.trans hy'

#print axioms sym_scale_square
#print axioms sym_C_positive
#print axioms sym_excess_nonnegative
#print axioms sym_rep_data
#print axioms symmetric_singleton

end
end MaisO51
