import MaisO51.FourShape
import MaisO51.CoexistBounds

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def coP : Parameters := ⟨3/5,9/10,coHi⟩
def coQ : Parameters := ⟨3/5,10/9,coHi/(9/10)⟩

theorem co_domain : Admissible coP ∧ Admissible coQ := by
  norm_num [Admissible,RayDomain,coP,coQ,coHi]

theorem shape_nonpos {p : Parameters} (hp : Admissible p) {i : WeakKind} {d h k T m : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hc : 0 < shapeC p m) (hw : loss p (scalePoint (1/d) h k T) ≤ m) :
    shapeDisc p i d h k m ≤ 0 := by
  have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*shapeC p m*d^2 by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) (sub_nonpos.mpr hw))
  rw [shape_square hp hd ht hs hu] at hn
  exact le_trans (le_add_of_nonneg_right (by positivity)) hn

theorem shape_aff_nonpos {p : Parameters} (hp : Admissible p) {d h k T m : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode .affine) d (-1) (1-k))
    (hc : 0 < shapeC p m-p.I*(1-p.S)^2/4)
    (hw : loss p (scalePoint (1/d) h k T) ≤ m) : shapeAffine p d h m ≤ 0 := by
  let R := shapeC p m-p.I*(1-p.S)^2/4
  let B := chartB .common p.S (1/d) h+p.I*2*rowVariance (1-p.S)*d
  have hr : 0 < R := hc
  have hi := hp.1.2.2
  have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*R*d^2 by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) (sub_nonpos.mpr hw))
  rw [shape_loss hp hd ht hs hu] at hn
  have e : 4*R*d^2*(shapeC p m*T^2-T*shapeB p .affine d h k+shapeA p .affine d h k) =
      shapeAffine p d h m+d^2*(2*R*T-B)^2+
      4*R*d^2*p.I*(offset (1-p.S) d k+(1-p.S)*T/2)^2 := by
    simp only [shapeAffine,shapeA,shapeB,R,B,chartA,chartB,affineA,affineB]
    ring
  rw [e] at hn
  exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) hn

#print axioms coP
#print axioms coQ
#print axioms co_domain
#print axioms shape_nonpos
#print axioms shape_aff_nonpos

end
end MaisO51
