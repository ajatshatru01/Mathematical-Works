import Mathlib.Tactic.FieldSimp
import MaisO51.BoxBasis

namespace MaisO51
noncomputable section
open Set


set_option maxHeartbeats 1500000

def boxRow0 (l _u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 1*n^8
  | 1 => 1*n^7*l
  | 2 => 1*n^6*l^2
  | 3 => 1*n^5*l^3
  | 4 => 1*n^4*l^4
  | 5 => 1*n^3*l^5
  | 6 => 1*n^2*l^6
  | 7 => 1*n*l^7
  | _ => 1*l^8

def boxRow1 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 8*n^8
  | 1 => 7*n^7*l+1*n^7*u
  | 2 => 6*n^6*l^2+2*n^6*l*u
  | 3 => 5*n^5*l^3+3*n^5*l^2*u
  | 4 => 4*n^4*l^4+4*n^4*l^3*u
  | 5 => 3*n^3*l^5+5*n^3*l^4*u
  | 6 => 2*n^2*l^6+6*n^2*l^5*u
  | 7 => 1*n*l^7+7*n*l^6*u
  | _ => 8*l^7*u

def boxRow2 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 28*n^8
  | 1 => 21*n^7*l+7*n^7*u
  | 2 => 15*n^6*l^2+12*n^6*l*u+1*n^6*u^2
  | 3 => 10*n^5*l^3+15*n^5*l^2*u+3*n^5*l*u^2
  | 4 => 6*n^4*l^4+16*n^4*l^3*u+6*n^4*l^2*u^2
  | 5 => 3*n^3*l^5+15*n^3*l^4*u+10*n^3*l^3*u^2
  | 6 => 1*n^2*l^6+12*n^2*l^5*u+15*n^2*l^4*u^2
  | 7 => 7*n*l^6*u+21*n*l^5*u^2
  | _ => 28*l^6*u^2

def boxRow3 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 56*n^8
  | 1 => 35*n^7*l+21*n^7*u
  | 2 => 20*n^6*l^2+30*n^6*l*u+6*n^6*u^2
  | 3 => 10*n^5*l^3+30*n^5*l^2*u+15*n^5*l*u^2+1*n^5*u^3
  | 4 => 4*n^4*l^4+24*n^4*l^3*u+24*n^4*l^2*u^2+4*n^4*l*u^3
  | 5 => 1*n^3*l^5+15*n^3*l^4*u+30*n^3*l^3*u^2+10*n^3*l^2*u^3
  | 6 => 6*n^2*l^5*u+30*n^2*l^4*u^2+20*n^2*l^3*u^3
  | 7 => 21*n*l^5*u^2+35*n*l^4*u^3
  | _ => 56*l^5*u^3

def boxRow4 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 70*n^8
  | 1 => 35*n^7*l+35*n^7*u
  | 2 => 15*n^6*l^2+40*n^6*l*u+15*n^6*u^2
  | 3 => 5*n^5*l^3+30*n^5*l^2*u+30*n^5*l*u^2+5*n^5*u^3
  | 4 => 1*n^4*l^4+16*n^4*l^3*u+36*n^4*l^2*u^2+16*n^4*l*u^3+1*n^4*u^4
  | 5 => 5*n^3*l^4*u+30*n^3*l^3*u^2+30*n^3*l^2*u^3+5*n^3*l*u^4
  | 6 => 15*n^2*l^4*u^2+40*n^2*l^3*u^3+15*n^2*l^2*u^4
  | 7 => 35*n*l^4*u^3+35*n*l^3*u^4
  | _ => 70*l^4*u^4

def boxRow5 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 56*n^8
  | 1 => 21*n^7*l+35*n^7*u
  | 2 => 6*n^6*l^2+30*n^6*l*u+20*n^6*u^2
  | 3 => 1*n^5*l^3+15*n^5*l^2*u+30*n^5*l*u^2+10*n^5*u^3
  | 4 => 4*n^4*l^3*u+24*n^4*l^2*u^2+24*n^4*l*u^3+4*n^4*u^4
  | 5 => 10*n^3*l^3*u^2+30*n^3*l^2*u^3+15*n^3*l*u^4+1*n^3*u^5
  | 6 => 20*n^2*l^3*u^3+30*n^2*l^2*u^4+6*n^2*l*u^5
  | 7 => 35*n*l^3*u^4+21*n*l^2*u^5
  | _ => 56*l^3*u^5

def boxRow6 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 28*n^8
  | 1 => 7*n^7*l+21*n^7*u
  | 2 => 1*n^6*l^2+12*n^6*l*u+15*n^6*u^2
  | 3 => 3*n^5*l^2*u+15*n^5*l*u^2+10*n^5*u^3
  | 4 => 6*n^4*l^2*u^2+16*n^4*l*u^3+6*n^4*u^4
  | 5 => 10*n^3*l^2*u^3+15*n^3*l*u^4+3*n^3*u^5
  | 6 => 15*n^2*l^2*u^4+12*n^2*l*u^5+1*n^2*u^6
  | 7 => 21*n*l^2*u^5+7*n*l*u^6
  | _ => 28*l^2*u^6

def boxRow7 (l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 8*n^8
  | 1 => 1*n^7*l+7*n^7*u
  | 2 => 2*n^6*l*u+6*n^6*u^2
  | 3 => 3*n^5*l*u^2+5*n^5*u^3
  | 4 => 4*n^4*l*u^3+4*n^4*u^4
  | 5 => 5*n^3*l*u^4+3*n^3*u^5
  | 6 => 6*n^2*l*u^5+2*n^2*u^6
  | 7 => 7*n*l*u^6+1*n*u^7
  | _ => 8*l*u^7

def boxRow8 (_l u n : ℤ) (j : Fin 9) : ℤ :=
  match j.val with
  | 0 => 1*n^8
  | 1 => 1*n^7*u
  | 2 => 1*n^6*u^2
  | 3 => 1*n^5*u^3
  | 4 => 1*n^4*u^4
  | 5 => 1*n^3*u^5
  | 6 => 1*n^2*u^6
  | 7 => 1*n*u^7
  | _ => 1*u^8

def boxMatrix (l u n : ℤ) (i : Fin 9) : BoxVector ℤ :=
  match i.val with
  | 0 => boxRow0 l u n
  | 1 => boxRow1 l u n
  | 2 => boxRow2 l u n
  | 3 => boxRow3 l u n
  | 4 => boxRow4 l u n
  | 5 => boxRow5 l u n
  | 6 => boxRow6 l u n
  | 7 => boxRow7 l u n
  | _ => boxRow8 l u n

set_option maxHeartbeats 4000000 in
theorem box_matrix_test (l u n : ℤ) (hn : 0 < (n:ℝ)) (h : (l:ℝ) < u)
    {x : ℝ} (hl : l ≤ (n:ℝ)*x) (hu : (n:ℝ)*x ≤ u) :
    BoxTest (boxMatrix l u n) x := by
  let t := ((n:ℝ)*x-l)/((u:ℝ)-l)
  have hd : 0 < (u:ℝ)-l := sub_pos.mpr h
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,(div_le_one hd).mpr (by linarith)⟩
  have he : (1-t)*l+t*u = (n:ℝ)*x := by
    unfold t
    field_simp
    ring
  apply box_test_of_blend _ _ ht (show 0 < (n:ℝ)^8 by positivity)
  funext j
  have aux : ((n:ℝ)^8 * x^j.val) =
      (n:ℝ)^(8-j.val) * ((1-t)*l+t*u)^j.val := by
    rw [he,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [Pi.smul_apply,smul_eq_mul,boxPowers,aux]
  fin_cases j <;> norm_num [boxBlend,boxCast,boxMatrix,boxRow0,boxRow1,boxRow2,boxRow3,boxRow4,boxRow5,boxRow6,boxRow7,boxRow8] <;> ring

#print axioms boxRow0
#print axioms boxRow1
#print axioms boxRow2
#print axioms boxRow3
#print axioms boxRow4
#print axioms boxRow5
#print axioms boxRow6
#print axioms boxRow7
#print axioms boxRow8
#print axioms boxMatrix
#print axioms box_matrix_test

end
end MaisO51
