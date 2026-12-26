import MaisO51.HalfShape
import MaisO51.AsymmetricCases

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def fifthParams : Parameters := ⟨1/5,1,1/200⟩

theorem fifth_domain : Admissible fifthParams := by
  norm_num [Admissible,RayDomain,fifthParams]

theorem fifth_trial {z : Config} (hz : Winner fifthParams z) :
    loss fifthParams z < 106592617/1000000000 := by
  have e : ∃ y, loss fifthParams y < 106592617/1000000000 := by
    refine trial_compare _ _ fifth_domain (489113/100000) (493748/100000)
      (62312/100000) (-129321/100000) .affine ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [fifthParams,closedChamber,closedSide,weakCode,chartA,
      chartB,commonA,commonB,affineA,affineB,offset,rowVariance,qVal]
  obtain ⟨y,hy⟩ := e
  exact lt_of_le_of_lt (hz y) hy

def fifthA (i : WeakKind) (d h k : ℝ) :=
  chartA .common (1/5) (1/d) h + chartA i (1/5) d k + 1/100

def fifthB (i : WeakKind) (d h k : ℝ) :=
  chartB .common (1/5) (1/d) h + chartB i (1/5) d k

def fifthDisc (i : WeakKind) (d h k m : ℝ) :=
  d^2*(4*(8/15-m)*fifthA i d h k - (fifthB i d h k)^2)

def fifthR (m : ℝ) := 8/15-m-4/25

def fifthA0 (d h : ℝ) :=
  chartA .common (1/5) (1/d) h + 8/75*(d^2+1) + 1/100

def fifthB0 (d h : ℝ) :=
  chartB .common (1/5) (1/d) h + 2*(8/75)*d

def fifthF (d h m : ℝ) := d^2*(4*fifthR m*fifthA0 d h - (fifthB0 d h)^2)

theorem fifth_loss {i : WeakKind} {d h k T : ℝ} (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k)) (m : ℝ) :
    T^2*(loss fifthParams (scalePoint (1/d) h k T)-m) =
      (8/15-m)*T^2 - T*fifthB i d h k + fifthA i d h k := by
  obtain ⟨u,v⟩ := chart_values (S:=1/5) (by norm_num) (by norm_num) (one_div_pos.mpr hd).ne' hs
  obtain ⟨w,y⟩ := chart_values (S:=1/5) (by norm_num) (by norm_num) hd.ne' hu
  rw [scale_identity fifth_domain (one_div_pos.mpr hd) ht]
  simp only [fifthParams,one_div_one_div,u,v,w,y]
  norm_num [fifthA,fifthB,qVal]
  ring

theorem fifth_identity {d h k T : ℝ} (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode .affine) d (-1) (1-k)) (m : ℝ) :
    4*fifthR m*d^2*(T^2*(loss fifthParams (scalePoint (1/d) h k T)-m)) =
      fifthF d h m + d^2*(2*fifthR m*T-fifthB0 d h)^2 +
      4*fifthR m*d^2*(offset (4/5) d k + 2*T/5)^2 := by
  rw [fifth_loss hd ht hs hu]
  norm_num [fifthF,fifthA0,fifthB0,fifthR,fifthA,fifthB,chartA,chartB,
    affineA,affineB,rowVariance]
  ring

theorem fifth_negative {i : WeakKind} {d h k T : ℝ} (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : Winner fifthParams (scalePoint (1/d) h k T)) :
    fifthDisc i d h k (106592617/1000000000) < 0 := by
  have hn := mul_neg_of_pos_of_neg (sq_pos_of_pos ht) (sub_neg.mpr (fifth_trial hw))
  rw [fifth_loss hd ht hs hu] at hn
  unfold fifthDisc
  apply mul_neg_of_pos_of_neg (sq_pos_of_pos hd)
  linarith only [hn,sq_nonneg (2*(8/15-106592617/1000000000)*T-fifthB i d h k)]

theorem fifth_affine_negative {d h k T m : ℝ} (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode .affine) d (-1) (1-k))
    (hr : 0 < fifthR m) (hw : loss fifthParams (scalePoint (1/d) h k T) < m) :
    fifthF d h m < 0 := by
  have hn := mul_neg_of_pos_of_neg (show 0 < 4*fifthR m*d^2 by positivity)
    (mul_neg_of_pos_of_neg (sq_pos_of_pos ht) (sub_neg.mpr hw))
  rw [fifth_identity hd ht hs hu] at hn
  exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) hn

#print axioms fifthParams
#print axioms fifth_domain
#print axioms fifth_trial
#print axioms fifthA
#print axioms fifthB
#print axioms fifthDisc
#print axioms fifthR
#print axioms fifthA0
#print axioms fifthB0
#print axioms fifthF
#print axioms fifth_loss
#print axioms fifth_identity
#print axioms fifth_negative
#print axioms fifth_affine_negative

end
end MaisO51
