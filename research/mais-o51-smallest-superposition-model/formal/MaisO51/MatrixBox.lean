import MaisO51.MatrixPacking

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def matPos (a b c d e f : ℤ) : Bool :=
  decide (0 < a ∧ 0 < a*d-b^2 ∧ 0 < (a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2)

def matForm (a b c d e f u v w : ℝ) :=
  a*u^2+2*b*u*v+2*c*u*w+d*v^2+2*e*v*w+f*w^2

theorem mat_pos_real {a b c d e f u v w : ℝ} (ha : 0 < a) (hb : 0 < a*d-b^2)
    (hc : 0 < (a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2)
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) : 0 < matForm a b c d e f u v w := by
  have eq : a*(a*d-b^2)*matForm a b c d e f u v w =
      (a*d-b^2)*(a*u+b*v+c*w)^2 + ((a*d-b^2)*v+(a*e-b*c)*w)^2 +
      ((a*d-b^2)*(a*f-c^2)-(a*e-b*c)^2)*w^2 := by unfold matForm; ring
  apply pos_of_mul_pos_right _ (mul_pos ha hb).le
  rw [eq]
  by_cases hw : w = 0
  · subst w
    simp only [mul_zero,add_zero,show (0:ℝ)^2 = 0 by norm_num]
    by_cases hv : v = 0
    · subst v
      have hu : u ≠ 0 := by simpa using hn
      simpa using mul_pos hb (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hu))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hb.le (sq_nonneg _))
        (sq_pos_of_ne_zero (mul_ne_zero hb.ne' hv))
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sq_nonneg _))
      (mul_pos hc (sq_pos_of_ne_zero hw))

def matDigit (g : MatIndex → ℕ) (i : Fin 6) : ℤ :=
  (g (i,true) : ℤ) - (g (i,false) : ℤ)

def matCompare (g : MatIndex → ℕ) :=
  matPos (matDigit g 0) (matDigit g 1) (matDigit g 2) (matDigit g 3) (matDigit g 4) (matDigit g 5)

def matEval (p : MatTerms) (x y z : BoxVector ℝ) (u v w : ℝ) :=
  matForm (boxEval (p 0) x y z) (boxEval (p 1) x y z) (boxEval (p 2) x y z)
    (boxEval (p 3) x y z) (boxEval (p 4) x y z) (boxEval (p 5) x y z) u v w

theorem mat_corner {b : ℕ} {p : MatTerms} {x y z : Fin 9 → BoxVector ℤ}
    (he : matCheck b p x y z matCompare = true) (i j k : Fin 9)
    {u v w : ℝ} (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    0 < matEval p (boxCast (x i)) (boxCast (y j)) (boxCast (z k)) u v w := by
  have h := mat_sound he i j k
  simp only [matCheck,Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨_,hx⟩,hy⟩,hz⟩,_⟩,_⟩ := he
  simp [rowsOK,List.all_eq_true] at hx hy hz
  simp only [matCompare,matPos,matDigit,decide_eq_true_eq] at h
  unfold matEval
  simp only [box_cast,natEval_eq _ _ _ _ (hx i) (hy j) (hz k)]
  apply mat_pos_real _ _ _ hn
  · exact_mod_cast h.1
  · exact_mod_cast h.2.1
  · exact_mod_cast h.2.2

theorem mat_linear (p : MatTerms) (x y z : BoxVector ℝ) (u v w : ℝ) :
    boxLinear (fun a => matEval p a y z u v w) ∧
    boxLinear (fun a => matEval p x a z u v w) ∧
    boxLinear (fun a => matEval p x y a u v w) := by
  have h (i : Fin 6) := box_linear (p i) x y z
  simp only [boxLinear,matEval,matForm,(h _).1.1,(h _).1.2,(h _).2.1.1,
    (h _).2.1.2,(h _).2.2.1,(h _).2.2.2]
  repeat' first | constructor | intro
  all_goals ring

theorem mat_box {b : ℕ} {p : MatTerms} {X Y Z : Fin 9 → BoxVector ℤ} {x y z u v w : ℝ}
    (he : matCheck b p X Y Z matCompare = true)
    (hx : BoxTest X x) (hy : BoxTest Y y) (hz : BoxTest Z z)
    (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    0 < matEval p (boxPowers x) (boxPowers y) (boxPowers z) u v w := by
  apply hx _ (mat_linear p (boxPowers x) _ _ u v w).1
  intro i
  apply hy _ (mat_linear p _ (boxPowers y) _ u v w).2.1
  intro j
  apply hz _ (mat_linear p _ _ (boxPowers z) u v w).2.2
  exact fun k => mat_corner he i j k hn

def matrixZero : MatTerms := fun _ => []

theorem matrix_reject : matCheck (2^64) matrixZero (boxMatrix 0 1 1)
    (boxMatrix 0 1 1) (boxMatrix 0 1 1) matCompare = false := by decide +kernel

#print axioms matPos
#print axioms matForm
#print axioms mat_pos_real
#print axioms matDigit
#print axioms matCompare
#print axioms matEval
#print axioms mat_corner
#print axioms mat_linear
#print axioms mat_box
#print axioms matrixZero
#print axioms matrix_reject

end
end MaisO51
