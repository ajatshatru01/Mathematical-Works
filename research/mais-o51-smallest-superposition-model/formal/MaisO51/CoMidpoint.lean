import MaisO51.CoLocal
import MaisO51.CoFront

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def coAt (c : ℝ) : Parameters := ⟨3/5,9/10,c⟩

def coDelta (c : ℝ) := 8*(127/750)*(c-coHi)

def coDisc (c d h k : ℝ) := coValue d h k + coDelta c*d^2

theorem co_delta_eq {d : ℝ} (hd : 0 < d) (h k c : ℝ) :
    shapeDisc (coAt c) .common d h (d*k) (21/250) = coDisc c d h k := by
  unfold coDisc
  rw [← co_eval,coFrontK_eq hd]
  norm_num [shapeDisc,shapeC,shapeB,shapeA,coAt,coP,coDelta,qVal]
  ring

theorem co_midpoint {c d h k a b r : ℝ} (hc : coLo < c) (hx : coBox d h k)
    (hy : coBox a b r) (hn : ∀ x y z, coBox x y z → 0 ≤ coDisc c x y z)
    (h1 : coDisc c d h k ≤ 0) (h2 : coDisc c a b r ≤ 0) :
    d = a ∧ h = b ∧ k = r := by
  let X := (d+a)/2
  let Y := (h+b)/2
  let Z := (k+r)/2
  have hm : coBox X Y Z := by
    have aux {x y l u : ℝ} (p : x ∈ Icc l u) (q : y ∈ Icc l u) :
        (x+y)/2 ∈ Icc l u := ⟨by linarith [p.1,q.1],by linarith [p.2,q.2]⟩
    exact ⟨aux hx.1 hy.1,aux hx.2.1 hy.2.1,aux hx.2.2 hy.2.2⟩
  have L := co_lower hm hx
  have R := co_lower hm hy
  have M := hn X Y Z hm
  have he : -(1/10000:ℝ) ≤ coDelta c := by
    unfold coDelta coHi
    unfold coLo at hc
    linarith
  have e : (d-a)^2 + (h-b)^2 + (k-r)^2 ≤ 0 := by
    unfold coDisc at h1 h2 M
    unfold X Y Z at L R M
    linarith only [L,R,M,h1,h2,mul_le_mul_of_nonneg_right he (sq_nonneg (d-a)),
      sq_nonneg (d-a),sq_nonneg (h-b),sq_nonneg (k-r)]
  have aux {x : ℝ} (u : x^2 ≤ 0) : x = 0 := by
    by_contra ne
    exact not_lt.mpr u (sq_pos_of_ne_zero ne)
  exact ⟨sub_eq_zero.mp (aux (by linarith [sq_nonneg (h-b),sq_nonneg (k-r)])),
    sub_eq_zero.mp (aux (by linarith [sq_nonneg (d-a),sq_nonneg (k-r)])),
    sub_eq_zero.mp (aux (by linarith [sq_nonneg (d-a),sq_nonneg (h-b)]))⟩

#print axioms coAt
#print axioms coDelta
#print axioms coDisc
#print axioms co_delta_eq
#print axioms co_midpoint

end
end MaisO51
