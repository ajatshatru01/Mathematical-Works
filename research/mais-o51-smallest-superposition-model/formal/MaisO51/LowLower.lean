import MaisO51.LowRoot

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem affine_square {p : Parameters} (hp : Admissible p) {d h k T : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode .affine) d (-1) (1-k)) (m : ℝ) :
    let R := shapeC p m-p.I*(1-p.S)^2/4
    let B := chartB .common p.S (1/d) h+p.I*2*rowVariance (1-p.S)*d
    4*R*d^2*(T^2*(loss p (scalePoint (1/d) h k T)-m)) =
      shapeAffine p d h m+d^2*(2*R*T-B)^2+
      4*R*d^2*p.I*(offset (1-p.S) d k+(1-p.S)*T/2)^2 := by
  rw [shape_loss hp hd ht hs hu]
  simp only [shapeAffine,shapeA,shapeB,chartA,chartB,affineA,affineB]
  ring

theorem low_improve {f l : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (he : lowRootPoly f = 0)
    (hl : 0 < l) (hlt : l < lowPenalty f) :
    ∃ z, loss (lowAt l) z < lowAxis := by
  have hp : Admissible (lowAt l) := ⟨by norm_num [lowAt,RayDomain],hl⟩
  let h := 1-f
  have h0 : lowAff l 0 h < 0 := by
    unfold h
    rw [low_tangent he]
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div,add_zero]
    linarith
  have hc : Continuous (fun d => lowAff l d h) := by unfold lowAff; fun_prop
  obtain ⟨δ,hδ,hf'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=0))
    _ (neg_pos.mpr h0)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hδ (show (0:ℝ) < 1/10 by norm_num))
  have hu := lt_of_lt_of_le hd' (min_le_right _ _)
  have hm := hf' (x:=d) (by rw [Real.dist_eq,sub_zero,abs_of_pos hd]; exact lt_of_lt_of_le hd' (min_le_left _ _))
  rw [Real.dist_eq] at hm
  have neg : lowAff l d h < 0 := by linarith [(abs_lt.mp hm).2]
  let p := lowAt l
  let R := shapeC p lowAxis-p.I*(1-p.S)^2/4
  let B := chartB .common p.S (1/d) h+p.I*2*rowVariance (1-p.S)*d
  let T := B/(2*R)
  let k := 1-(1-p.S)*(1-d)/2-(1-p.S)*T/2
  have hr : R = 7/30 := by norm_num [R,p,lowAt,shapeC,qVal,lowAxis]
  have hr' : 0 < R := by rw [hr]; norm_num
  have hx : 10 ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith)
  have hh : h ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hf.2,sub_le_self _ hf.1⟩
  have ht : 3 < T := by
    unfold T
    rw [hr]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 2*(7/30))).mpr
    unfold B
    simp only [p,lowAt,chartB,commonB]
    apply lt_add_of_lt_of_nonneg _ (by unfold rowVariance; norm_num; positivity)
    apply lt_add_of_lt_of_nonneg _ (by positivity)
    unfold affineB rowVariance offset
    have aux (x y : ℝ) (a : 10 ≤ x) (b : y ≤ 1) :
        3*(2*(7/30)) < 2*((1-3/10)/3-((1-3/10)/2)^2)*x -
          (1-3/10)*(y-1+(1-3/10)*(1-x)/2) := by linarith only [a,b]
    exact aux _ _ hx hh.2
  have hk : k ≤ 0 := by simp only [k,p,lowAt]; linarith
  have hs : closedChamber (weakCode .common) (1/d) (-1) (1-h) := by
    have aux (x y : ℝ) (a : 10 ≤ x) (b : y ∈ Icc (0:ℝ) 1) :
        closedChamber (weakCode .common) x (-1) (1-y) := by
      simp [closedChamber,closedSide,weakCode]
      all_goals repeat' first | constructor | linarith only [a,b.1,b.2]
    exact aux _ _ hx hh
  have hw : closedChamber (weakCode .affine) d (-1) (1-k) := by
    simp [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith
  have ht' : 0 < T := by linarith
  have eq := affine_square hp hd ht' hs hw lowAxis
  change 4*R*d^2*(T^2*(loss p (scalePoint (1/d) h k T)-lowAxis)) =
    shapeAffine p d h lowAxis+d^2*(2*R*T-B)^2+
      4*R*d^2*p.I*(offset (1-p.S) d k+(1-p.S)*T/2)^2 at eq
  have e₁ : 2*R*T = B := mul_div_cancel₀ _ (by positivity)
  have e₂ : offset (1-p.S) d k+(1-p.S)*T/2 = 0 := by unfold offset k; ring
  rw [e₁,sub_self,e₂,low_aff_eq hd] at eq
  refine ⟨scalePoint (1/d) h k T,lt_of_not_ge ?_⟩
  intro hn
  have hg := mul_nonneg (show 0 ≤ 4*R*d^2 by positivity) (mul_nonneg (sq_nonneg T) (sub_nonneg.mpr hn))
  rw [eq] at hg
  linarith only [hg,mul_neg_of_pos_of_neg (sq_pos_of_pos hd) neg]

#print axioms affine_square
#print axioms low_improve

end
end MaisO51
