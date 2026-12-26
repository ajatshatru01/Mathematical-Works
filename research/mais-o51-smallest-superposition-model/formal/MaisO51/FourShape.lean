import MaisO51.TieShape
import MaisO51.FifthGlobal

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def fourP : Parameters := ⟨4/5,1/5,1/500⟩

def fourQ : Parameters := ⟨4/5,5,1/100⟩

theorem four_domain : Admissible fourP ∧ Admissible fourQ := by
  norm_num [fourP,fourQ,Admissible,RayDomain]

theorem forward_trial {z : Config} (hz : Winner fourP z) :
    loss fourP z < 10364756/1000000000 := by
  have e : ∃ y, loss fourP y < 10364756/1000000000 := by
    refine trial_compare _ _ four_domain.1 (144368/100000) (139476/100000)
      (99259/100000) (91709/100000) .mixed ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fourP,closedChamber,closedSide,weakCode,chartA,
      chartB,commonA,commonB,affineA,affineB,offset,rowVariance,qVal]
  obtain ⟨y,hy⟩ := e
  exact lt_of_le_of_lt (hz y) hy

theorem backward_trial {z : Config} (hz : Winner fourQ z) :
    loss fourQ z < 5182378/100000000 := by
  have e : dual fourQ = fourP := by norm_num [fourP,fourQ,dual]
  have h := (reciprocal_winner four_domain.2 z).mp hz
  rw [loss_exchange fourQ four_domain.2.1,e]
  rw [e] at h
  change 5*loss fourP (exchangeFeatures z) < _
  linarith only [forward_trial h]

def shapeA (p : Parameters) (i : WeakKind) (d h k : ℝ) :=
  chartA .common p.S (1/d) h + p.I*chartA i p.S d k + 2*p.lam

def shapeB (p : Parameters) (i : WeakKind) (d h k : ℝ) :=
  chartB .common p.S (1/d) h + p.I*chartB i p.S d k

def shapeC (p : Parameters) (m : ℝ) := (1+p.I)*qVal p.S/3-m

def shapeDisc (p : Parameters) (i : WeakKind) (d h k m : ℝ) :=
  d^2*(4*shapeC p m*shapeA p i d h k - (shapeB p i d h k)^2)

def shapeAffine (p : Parameters) (d h m : ℝ) :=
  let v := rowVariance (1-p.S)
  let A := chartA .common p.S (1/d) h + p.I*v*(d^2+1) + 2*p.lam
  let B := chartB .common p.S (1/d) h + p.I*2*v*d
  d^2*(4*(shapeC p m-p.I*(1-p.S)^2/4)*A-B^2)

theorem shape_loss {p : Parameters} (hp : Admissible p) {i : WeakKind} {d h k T : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k)) (m : ℝ) :
    T^2*(loss p (scalePoint (1/d) h k T)-m) =
      shapeC p m*T^2 - T*shapeB p i d h k + shapeA p i d h k := by
  obtain ⟨u,v⟩ := chart_values hp.1.1 hp.1.2.1 (one_div_pos.mpr hd).ne' hs
  obtain ⟨w,y⟩ := chart_values hp.1.1 hp.1.2.1 hd.ne' hu
  rw [scale_identity hp (one_div_pos.mpr hd) ht,one_div_one_div,u,v,w,y]
  unfold shapeA shapeB shapeC
  ring

theorem shape_square {p : Parameters} (hp : Admissible p) {i : WeakKind} {d h k T : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k)) (m : ℝ) :
    4*shapeC p m*d^2*(T^2*(loss p (scalePoint (1/d) h k T)-m)) =
      shapeDisc p i d h k m + d^2*(2*shapeC p m*T-shapeB p i d h k)^2 := by
  rw [shape_loss hp hd ht hs hu]
  unfold shapeDisc
  ring

theorem shape_negative {p : Parameters} (hp : Admissible p) {i : WeakKind} {d h k T m : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hc : 0 < shapeC p m) (hw : loss p (scalePoint (1/d) h k T) < m) :
    shapeDisc p i d h k m < 0 := by
  have hn := mul_neg_of_pos_of_neg (show 0 < 4*shapeC p m*d^2 by positivity)
    (mul_neg_of_pos_of_neg (sq_pos_of_pos ht) (sub_neg.mpr hw))
  rw [shape_square hp hd ht hs hu] at hn
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hn

theorem shape_aff_negative {p : Parameters} (hp : Admissible p) {d h k T m : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode .affine) d (-1) (1-k))
    (hc : 0 < shapeC p m-p.I*(1-p.S)^2/4)
    (hw : loss p (scalePoint (1/d) h k T) < m) : shapeAffine p d h m < 0 := by
  let R := shapeC p m-p.I*(1-p.S)^2/4
  let B := chartB .common p.S (1/d) h+p.I*2*rowVariance (1-p.S)*d
  have hr : 0 < R := hc
  have hi := hp.1.2.2
  have hn := mul_neg_of_pos_of_neg (show 0 < 4*R*d^2 by positivity)
    (mul_neg_of_pos_of_neg (sq_pos_of_pos ht) (sub_neg.mpr hw))
  rw [shape_loss hp hd ht hs hu] at hn
  have e : 4*R*d^2*(shapeC p m*T^2-T*shapeB p .affine d h k+shapeA p .affine d h k) =
      shapeAffine p d h m+d^2*(2*R*T-B)^2+
      4*R*d^2*p.I*(offset (1-p.S) d k+(1-p.S)*T/2)^2 := by
    simp only [shapeAffine,shapeA,shapeB,R,B,chartA,chartB,affineA,affineB]
    ring
  rw [e] at hn
  exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) hn

#print axioms fourP
#print axioms fourQ
#print axioms four_domain
#print axioms forward_trial
#print axioms backward_trial
#print axioms shapeA
#print axioms shapeB
#print axioms shapeC
#print axioms shapeDisc
#print axioms shapeAffine
#print axioms shape_loss
#print axioms shape_square
#print axioms shape_negative
#print axioms shape_aff_negative

end
end MaisO51
