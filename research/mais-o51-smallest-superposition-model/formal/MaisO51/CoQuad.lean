import MaisO51.CoBounds

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def coQuad (d h k u v w : ℝ) :=
  (coXX d h k*u+coXY d h k*v+coXZ d h k*w)*u+
  (coXY d h k*u+coYY d h k*v+coYZ d h k*w)*v+
  (coXZ d h k*u+coYZ d h k*v+coZZ d h k*w)*w

theorem co_quad_bound {d h k : ℝ} (hb : coBox d h k) (u v w : ℝ) :
    (u^2+v^2+w^2)/1000 ≤ coQuad d h k u v w := by
  obtain ⟨a,b,c,e,f,g,i,j,l⟩ := co_bounds hb
  let z := w
  let y := v-z/4
  let x := u-13/100*y+103/100*z
  have p := four_cross_bound (t:=1) b c x y
  have q := four_cross_bound (t:=2) e f x z
  have r := four_cross_bound (t:=2) i j y z
  have he : coQuad d h k u v w =
      2*(coH00 d h k*x^2+coH11 d h k*y^2+coH22 d h k*z^2+
        2*coH01 d h k*x*y+2*coH02 d h k*x*z+2*coH12 d h k*y*z) := by
    unfold coQuad coH00 coH01 coH02 coH11 coH12 coH22 x y z
    ring
  have hu : u^2+v^2+w^2 ≤ 4*x^2+4*y^2+6*z^2 := by
    have aux (X Y Z : ℝ) : (X+13/100*Y-103/100*Z)^2+(Y+Z/4)^2+Z^2 ≤
        4*X^2+4*Y^2+6*Z^2 := by
      linarith only [sq_nonneg (X-Y),sq_nonneg (X+Z),sq_nonneg (Y-Z),
        sq_nonneg X,sq_nonneg Y,sq_nonneg Z]
    convert aux x y z using 1
    unfold x y z
    ring
  rw [he]
  have A := mul_le_mul_of_nonneg_right a.le (sq_nonneg x)
  have B := mul_le_mul_of_nonneg_right g.le (sq_nonneg y)
  have C := mul_le_mul_of_nonneg_right l.le (sq_nonneg z)
  linear_combination hu/1000 + 2*p + q + r + 2*A + 2*B + 2*C +
    52/1000*(sq_nonneg x) + 326/1000*(sq_nonneg y) + 6/1000*(sq_nonneg z)

#print axioms coQuad
#print axioms co_quad_bound

end
end MaisO51
