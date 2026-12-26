import MaisO51.Bezout
import MaisO51.MixedBalance
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace MaisO51
noncomputable section
open MvPolynomial

def liftTerm {n : ℕ} [NeZero n] (c : ℂ) (i j l m : ℕ) : MvPolynomial (Fin n) ℂ :=
  C c * X 0 ^ i * X 1 ^ j * X 2 ^ l * X (⟨n-1,by have := NeZero.pos n; omega⟩) ^ m

theorem liftTerm_bound {n : ℕ} [NeZero n] (c : ℂ) (i j l m d : ℕ)
    (h : i+j+l+m ≤ d) : (liftTerm (n := n) c i j l m).totalDegree ≤ d := by
  unfold liftTerm
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_mul _ _) le_rfl)) le_rfl)) le_rfl).trans ?_)
  simpa using h

def commonSystem (s w L m : ℂ) : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![liftTerm (1 - s) 4 0 0 0 +
    liftTerm (-s*(s - 1)) 3 2 0 0 +
    liftTerm (-2) 3 1 0 0 +
    liftTerm (s - 1) 2 0 0 2 +
    liftTerm (s + 1) 3 0 0 0 +
    liftTerm ((s - 1)^2/3) 2 3 0 0 +
    liftTerm ((s - 1)^2/3) 0 3 0 2,
   liftTerm ((s - 1)^2/3) 0 0 3 2 +
    liftTerm ((s - 1)^2/3) 0 0 3 0 +
    liftTerm (-s*(s - 1)) 0 0 2 0 +
    liftTerm (-2) 1 0 1 0 +
    liftTerm (s - 1) 1 0 0 2 +
    liftTerm (s + 1) 2 0 0 0 +
    liftTerm (1 - s) 1 0 0 0,
   liftTerm (-(s - 1)/3) 5 0 0 0 +
    liftTerm (s - 1) 4 1 0 0 +
    liftTerm (-w*(s - 1)^2/12) 0 0 4 0 +
    liftTerm (-(s - 1)*(s + 1)/2) 4 0 0 0 +
    liftTerm (s*(s - 1)/3) 3 3 0 0 +
    liftTerm (1) 3 2 0 0 +
    liftTerm (-s - 1) 3 1 0 0 +
    liftTerm (s*w*(s - 1)/3) 0 0 3 0 +
    liftTerm (w) 1 0 2 0 +
    liftTerm (-w*(s + 1)) 2 0 1 0 +
    liftTerm (-((1+w)*(1-s)/3-m)) 1 0 0 4 +
    liftTerm ((6*L + 2*s*w + 2*s + w + 1)/3) 3 0 0 0 +
    liftTerm (-(s - 1)^2/12) 2 4 0 0 +
    liftTerm (w*(s - 1)) 1 0 1 0 +
    liftTerm (-w*(s - 1)*(s + 1)/2) 2 0 0 0 +
    liftTerm (-w*(s - 1)/3) 1 0 0 0,
   liftTerm (w*(s - 1)^2/12) 0 0 4 0 +
    liftTerm (-2*(s - 1)/3) 3 0 0 0 +
    liftTerm (s - 1) 2 1 0 0 +
    liftTerm (w*(s - 1)) 1 0 1 0 +
    liftTerm (-2*((1+w)*(1-s)/3-m)) 1 0 0 2 +
    liftTerm (-(s - 1)*(s + 1)*(w + 1)/2) 2 0 0 0 +
    liftTerm (-2*w*(s - 1)/3) 1 0 0 0 +
    liftTerm ((s - 1)^2/12) 0 4 0 0]

set_option maxHeartbeats 5000000 in
theorem commonSystem_degree (s w L m : ℂ) (i : Fin 4) :
    (commonSystem s w L m i).totalDegree ≤ (![5,5,6,4] : Fin 4 → ℕ) i := by
  fin_cases i <;> simp only [commonSystem,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta,Fin.reduceFinMk]
  all_goals
    repeat' first | refine (totalDegree_add _ _).trans (max_le ?_ ?_) | exact liftTerm_bound _ _ _ _ _ _ (by decide)

set_option maxHeartbeats 4000000 in
theorem commonSystem_eval0 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (commonSystem s w L m 0) = x 0 ^ 3 *
      (chartE .common s (x 0) (x 1) (x 3^2/x 0)) := by
  simp [commonSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  simp only [← one_div]
  field_simp [hx]
  ring

set_option maxHeartbeats 4000000 in
theorem commonSystem_eval1 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (commonSystem s w L m 1) = x 0 ^ 2 *
      (chartE .common s (1/x 0) (x 2/x 0) (x 3^2/x 0)) := by
  simp [commonSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  simp only [← one_div]
  field_simp [hx]
  ring

set_option maxHeartbeats 4000000 in
theorem commonSystem_eval2 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (commonSystem s w L m 2) = x 0 ^ 3 *
      (chartA .common s (x 0) (x 1) + w*chartA .common s (1/x 0) (x 2/x 0) + 2*L - ((1+w)*(1-s)/3-m)*(x 3^2/x 0)^2) := by
  simp [commonSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination ((x 2)^4*s^2*((x 0)⁻¹)^3*w*(x 0)^3/12 + (x 2)^4*s^2*((x 0)⁻¹)^2*w*(x 0)^2/12 + (x 2)^4*s^2*((x 0)⁻¹)*w*(x 0)/12 + (x 2)^4*s^2*w/12 - (x 2)^4*s*((x 0)⁻¹)^3*w*(x 0)^3/6 - (x 2)^4*s*((x 0)⁻¹)^2*w*(x 0)^2/6 - (x 2)^4*s*((x 0)⁻¹)*w*(x 0)/6 - (x 2)^4*s*w/6 + (x 2)^4*((x 0)⁻¹)^3*w*(x 0)^3/12 + (x 2)^4*((x 0)⁻¹)^2*w*(x 0)^2/12 + (x 2)^4*((x 0)⁻¹)*w*(x 0)/12 + (x 2)^4*w/12 - (x 2)^3*s^2*((x 0)⁻¹)^2*w*(x 0)^2/3 - (x 2)^3*s^2*((x 0)⁻¹)*w*(x 0)/3 - (x 2)^3*s^2*w/3 + (x 2)^3*s*((x 0)⁻¹)^2*w*(x 0)^2/3 + (x 2)^3*s*((x 0)⁻¹)*w*(x 0)/3 + (x 2)^3*s*w/3 - (x 2)^2*((x 0)⁻¹)*w*(x 0)^2 - (x 2)^2*w*(x 0) - (x 2)*s*((x 0)⁻¹)*w*(x 0)^2 + (x 2)*s*w*(x 0)^2 - (x 2)*s*w*(x 0) + (x 2)*((x 0)⁻¹)*w*(x 0)^2 + (x 2)*w*(x 0)^2 + (x 2)*w*(x 0) - m*(x 3)^4*((x 0)⁻¹)*(x 0)^2 - m*(x 3)^4*(x 0) + s^2*w*(x 0)^2/2 + s^2*(x 1)^4*(x 0)^2/12 - s*(x 3)^4*((x 0)⁻¹)*w*(x 0)^2/3 - s*(x 3)^4*((x 0)⁻¹)*(x 0)^2/3 - s*(x 3)^4*w*(x 0)/3 - s*(x 3)^4*(x 0)/3 + s*((x 0)⁻¹)*w*(x 0)^2/3 + s*w*(x 0)/3 - s*(x 1)^4*(x 0)^2/6 + (x 3)^4*((x 0)⁻¹)*w*(x 0)^2/3 + (x 3)^4*((x 0)⁻¹)*(x 0)^2/3 + (x 3)^4*w*(x 0)/3 + (x 3)^4*(x 0)/3 - ((x 0)⁻¹)*w*(x 0)^2/3 - w*(x 0)^2/2 - w*(x 0)/3 + (x 1)^4*(x 0)^2/12) * (mul_inv_cancel₀ hx)

set_option maxHeartbeats 4000000 in
theorem commonSystem_eval3 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (commonSystem s w L m 3) = x 0 ^ 2 *
      (chartB .common s (x 0) (x 1) + w*chartB .common s (1/x 0) (x 2/x 0) - 2*((1+w)*(1-s)/3-m)*(x 3^2/x 0)) := by
  simp [commonSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination (-(x 2)^4*s^2*((x 0)⁻¹)^3*w*(x 0)^3/12 - (x 2)^4*s^2*((x 0)⁻¹)^2*w*(x 0)^2/12 - (x 2)^4*s^2*((x 0)⁻¹)*w*(x 0)/12 - (x 2)^4*s^2*w/12 + (x 2)^4*s*((x 0)⁻¹)^3*w*(x 0)^3/6 + (x 2)^4*s*((x 0)⁻¹)^2*w*(x 0)^2/6 + (x 2)^4*s*((x 0)⁻¹)*w*(x 0)/6 + (x 2)^4*s*w/6 - (x 2)^4*((x 0)⁻¹)^3*w*(x 0)^3/12 - (x 2)^4*((x 0)⁻¹)^2*w*(x 0)^2/12 - (x 2)^4*((x 0)⁻¹)*w*(x 0)/12 - (x 2)^4*w/12 - (x 2)*s*w*(x 0) + (x 2)*w*(x 0) - 2*m*(x 3)^2*(x 0) - s^2*((x 0)⁻¹)*(x 1)^4*(x 0)/12 - s^2*(x 1)^4/12 - 2*s*(x 3)^2*w*(x 0)/3 - 2*s*(x 3)^2*(x 0)/3 + s*((x 0)⁻¹)*(x 1)^4*(x 0)/6 + 2*s*w*(x 0)/3 + s*(x 1)^4/6 + 2*(x 3)^2*w*(x 0)/3 + 2*(x 3)^2*(x 0)/3 - ((x 0)⁻¹)*(x 1)^4*(x 0)/12 - 2*w*(x 0)/3 - (x 1)^4/12) * (mul_inv_cancel₀ hx)

def mixedSystem (s w L m : ℂ) : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  ![liftTerm (1 - s) 4 0 0 0 +
    liftTerm (-s*(s - 1)) 3 2 0 0 +
    liftTerm (-2) 3 1 0 0 +
    liftTerm (s - 1) 2 0 0 2 +
    liftTerm (s + 1) 3 0 0 0 +
    liftTerm ((s - 1)^2/3) 2 3 0 0 +
    liftTerm ((s - 1)^2/3) 0 3 0 2,
   liftTerm (1 - s) 0 0 4 0 +
    liftTerm ((s - 1)^2) 0 0 2 2 +
    liftTerm (-2) 1 0 2 0 +
    liftTerm (s - 1) 1 0 0 2 +
    liftTerm (s + 1) 2 0 0 0 +
    liftTerm (-(s - 1)^2) 0 0 2 0 +
    liftTerm (-2*(s - 1)^2/3) 0 0 0 2 +
    liftTerm (1 - s) 1 0 0 0 +
    liftTerm ((s - 1)^2/3) 0 0 0 0,
   liftTerm (-(s - 1)/3) 5 0 0 0 +
    liftTerm (s - 1) 4 1 0 0 +
    liftTerm (-(s - 1)*(s + 1)/2) 4 0 0 0 +
    liftTerm (s*(s - 1)/3) 3 3 0 0 +
    liftTerm (1) 3 2 0 0 +
    liftTerm (-s - 1) 3 1 0 0 +
    liftTerm (w*(s - 1)/3) 0 0 6 0 +
    liftTerm (w) 1 0 4 0 +
    liftTerm (-w*(s + 1)) 2 0 2 0 +
    liftTerm (-((1+w)*(1-s)/3-m)) 1 0 0 4 +
    liftTerm ((6*L + 2*s*w + 2*s + w + 1)/3) 3 0 0 0 +
    liftTerm (-(s - 1)^2/12) 2 4 0 0 +
    liftTerm (w*(s - 1)^2/2) 0 0 4 0 +
    liftTerm (w*(s - 1)) 1 0 2 0 +
    liftTerm (-w*(s - 1)*(s + 1)/2) 2 0 0 0 +
    liftTerm (-w*(s - 1)^2/3) 0 0 2 0 +
    liftTerm (-w*(s - 1)/3) 1 0 0 0 +
    liftTerm (w*(s - 1)^2/12) 0 0 0 0,
   liftTerm (-2*(s - 1)/3) 3 0 0 0 +
    liftTerm (s - 1) 2 1 0 0 +
    liftTerm (w*(s - 1)^2/2) 0 0 4 0 +
    liftTerm (w*(s - 1)) 1 0 2 0 +
    liftTerm (-2*((1+w)*(1-s)/3-m)) 1 0 0 2 +
    liftTerm (-(s - 1)*(s + 1)*(w + 1)/2) 2 0 0 0 +
    liftTerm (-2*w*(s - 1)^2/3) 0 0 2 0 +
    liftTerm (-2*w*(s - 1)/3) 1 0 0 0 +
    liftTerm ((s - 1)^2/12) 0 4 0 0 +
    liftTerm (w*(s - 1)^2/4) 0 0 0 0]

set_option maxHeartbeats 5000000 in
theorem mixedSystem_degree (s w L m : ℂ) (i : Fin 4) :
    (mixedSystem s w L m i).totalDegree ≤ (![5,4,6,4] : Fin 4 → ℕ) i := by
  fin_cases i <;> simp only [mixedSystem,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta,Fin.reduceFinMk]
  all_goals
    repeat' first | refine (totalDegree_add _ _).trans (max_le ?_ ?_) | exact liftTerm_bound _ _ _ _ _ _ (by decide)

set_option maxHeartbeats 4000000 in
theorem mixedSystem_eval0 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (mixedSystem s w L m 0) = x 0 ^ 3 *
      (chartE .common s (x 0) (x 1) (x 3^2/x 0)) := by
  simp [mixedSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  simp only [← one_div]
  field_simp [hx]
  ring

set_option maxHeartbeats 4000000 in
theorem mixedSystem_eval1 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (mixedSystem s w L m 1) = x 0 ^ 2 *
      (chartE .mixed s (1/x 0) (x 2^2/x 0) (x 3^2/x 0)) := by
  simp [mixedSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination ((x 2)^4*s*((x 0)⁻¹)*(x 0) + (x 2)^4*s - (x 2)^4*((x 0)⁻¹)*(x 0) - (x 2)^4 - (x 2)^2*s^2*(x 3)^2*((x 0)⁻¹)*(x 0) - (x 2)^2*s^2*(x 3)^2 + (x 2)^2*s^2*((x 0)⁻¹)*(x 0) + (x 2)^2*s^2 + 2*(x 2)^2*s*(x 3)^2*((x 0)⁻¹)*(x 0) + 2*(x 2)^2*s*(x 3)^2 - 2*(x 2)^2*s*((x 0)⁻¹)*(x 0) - 2*(x 2)^2*s - (x 2)^2*(x 3)^2*((x 0)⁻¹)*(x 0) - (x 2)^2*(x 3)^2 + (x 2)^2*((x 0)⁻¹)*(x 0) + 2*(x 2)^2*(x 0) + (x 2)^2 + 2*s^2*(x 3)^2*((x 0)⁻¹)*(x 0)/3 + 2*s^2*(x 3)^2/3 - s^2*((x 0)⁻¹)*(x 0)/3 - s^2/3 - 4*s*(x 3)^2*((x 0)⁻¹)*(x 0)/3 - s*(x 3)^2*(x 0) - 4*s*(x 3)^2/3 + 2*s*((x 0)⁻¹)*(x 0)/3 + s*(x 0) + 2*s/3 + 2*(x 3)^2*((x 0)⁻¹)*(x 0)/3 + (x 3)^2*(x 0) + 2*(x 3)^2/3 - ((x 0)⁻¹)*(x 0)/3 - (x 0) - 1/3) * (mul_inv_cancel₀ hx)

set_option maxHeartbeats 4000000 in
theorem mixedSystem_eval2 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (mixedSystem s w L m 2) = x 0 ^ 3 *
      (chartA .common s (x 0) (x 1) + w*chartA .mixed s (1/x 0) (x 2^2/x 0) + 2*L - ((1+w)*(1-s)/3-m)*(x 3^2/x 0)^2) := by
  simp [mixedSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination ((x 2)^6*s^2*((x 0)⁻¹)^3*w*(x 0)^3/3 - 2*(x 2)^6*s*((x 0)⁻¹)^3*w*(x 0)^3/3 - (x 2)^6*s*((x 0)⁻¹)^2*w*(x 0)^2/3 - (x 2)^6*s*((x 0)⁻¹)*w*(x 0)/3 - (x 2)^6*s*w/3 + (x 2)^6*((x 0)⁻¹)^3*w*(x 0)^3/3 + (x 2)^6*((x 0)⁻¹)^2*w*(x 0)^2/3 + (x 2)^6*((x 0)⁻¹)*w*(x 0)/3 + (x 2)^6*w/3 - (x 2)^4*s^2*((x 0)⁻¹)^3*w*(x 0)^3/2 - (x 2)^4*s^2*((x 0)⁻¹)^2*w*(x 0)^2/2 - (x 2)^4*s^2*((x 0)⁻¹)*w*(x 0)/2 - (x 2)^4*s^2*w/2 + (x 2)^4*s*((x 0)⁻¹)^3*w*(x 0)^3 + (x 2)^4*s*((x 0)⁻¹)^2*w*(x 0)^2 + (x 2)^4*s*((x 0)⁻¹)*w*(x 0) + (x 2)^4*s*w - (x 2)^4*((x 0)⁻¹)^3*w*(x 0)^3/2 - (x 2)^4*((x 0)⁻¹)^2*w*(x 0)^2/2 - (x 2)^4*((x 0)⁻¹)*w*(x 0)^2 - (x 2)^4*((x 0)⁻¹)*w*(x 0)/2 - (x 2)^4*w*(x 0) - (x 2)^4*w/2 + (x 2)^2*s^2*((x 0)⁻¹)^3*w*(x 0)^3/3 + (x 2)^2*s^2*((x 0)⁻¹)^2*w*(x 0)^2/3 + (x 2)^2*s^2*((x 0)⁻¹)*w*(x 0)/3 + (x 2)^2*s^2*w/3 - 2*(x 2)^2*s*((x 0)⁻¹)^3*w*(x 0)^3/3 - 2*(x 2)^2*s*((x 0)⁻¹)^2*w*(x 0)^2/3 - (x 2)^2*s*((x 0)⁻¹)*w*(x 0)^2 - 2*(x 2)^2*s*((x 0)⁻¹)*w*(x 0)/3 + (x 2)^2*s*w*(x 0)^2 - (x 2)^2*s*w*(x 0) - 2*(x 2)^2*s*w/3 + (x 2)^2*((x 0)⁻¹)^3*w*(x 0)^3/3 + (x 2)^2*((x 0)⁻¹)^2*w*(x 0)^2/3 + (x 2)^2*((x 0)⁻¹)*w*(x 0)^2 + (x 2)^2*((x 0)⁻¹)*w*(x 0)/3 + (x 2)^2*w*(x 0)^2 + (x 2)^2*w*(x 0) + (x 2)^2*w/3 - m*(x 3)^4*((x 0)⁻¹)*(x 0)^2 - m*(x 3)^4*(x 0) - s^2*((x 0)⁻¹)^3*w*(x 0)^3/12 - s^2*((x 0)⁻¹)^2*w*(x 0)^2/12 - s^2*((x 0)⁻¹)*w*(x 0)/12 + s^2*w*(x 0)^2/2 - s^2*w/12 + s^2*(x 1)^4*(x 0)^2/12 - s*(x 3)^4*((x 0)⁻¹)*w*(x 0)^2/3 - s*(x 3)^4*((x 0)⁻¹)*(x 0)^2/3 - s*(x 3)^4*w*(x 0)/3 - s*(x 3)^4*(x 0)/3 + s*((x 0)⁻¹)^3*w*(x 0)^3/6 + s*((x 0)⁻¹)^2*w*(x 0)^2/6 + s*((x 0)⁻¹)*w*(x 0)^2/3 + s*((x 0)⁻¹)*w*(x 0)/6 + s*w*(x 0)/3 + s*w/6 - s*(x 1)^4*(x 0)^2/6 + (x 3)^4*((x 0)⁻¹)*w*(x 0)^2/3 + (x 3)^4*((x 0)⁻¹)*(x 0)^2/3 + (x 3)^4*w*(x 0)/3 + (x 3)^4*(x 0)/3 - ((x 0)⁻¹)^3*w*(x 0)^3/12 - ((x 0)⁻¹)^2*w*(x 0)^2/12 - ((x 0)⁻¹)*w*(x 0)^2/3 - ((x 0)⁻¹)*w*(x 0)/12 - w*(x 0)^2/2 - w*(x 0)/3 - w/12 + (x 1)^4*(x 0)^2/12) * (mul_inv_cancel₀ hx)

set_option maxHeartbeats 4000000 in
theorem mixedSystem_eval3 (s w L m : ℂ) (x : Fin 4 → ℂ) (hx : x 0 ≠ 0) :
    eval x (mixedSystem s w L m 3) = x 0 ^ 2 *
      (chartB .common s (x 0) (x 1) + w*chartB .mixed s (1/x 0) (x 2^2/x 0) - 2*((1+w)*(1-s)/3-m)*(x 3^2/x 0)) := by
  simp [mixedSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination (-(x 2)^4*s^2*((x 0)⁻¹)^3*w*(x 0)^3/2 - (x 2)^4*s^2*((x 0)⁻¹)^2*w*(x 0)^2/2 - (x 2)^4*s^2*((x 0)⁻¹)*w*(x 0)/2 - (x 2)^4*s^2*w/2 + (x 2)^4*s*((x 0)⁻¹)^3*w*(x 0)^3 + (x 2)^4*s*((x 0)⁻¹)^2*w*(x 0)^2 + (x 2)^4*s*((x 0)⁻¹)*w*(x 0) + (x 2)^4*s*w - (x 2)^4*((x 0)⁻¹)^3*w*(x 0)^3/2 - (x 2)^4*((x 0)⁻¹)^2*w*(x 0)^2/2 - (x 2)^4*((x 0)⁻¹)*w*(x 0)/2 - (x 2)^4*w/2 + 2*(x 2)^2*s^2*((x 0)⁻¹)^3*w*(x 0)^3/3 + 2*(x 2)^2*s^2*((x 0)⁻¹)^2*w*(x 0)^2/3 + 2*(x 2)^2*s^2*((x 0)⁻¹)*w*(x 0)/3 + 2*(x 2)^2*s^2*w/3 - 4*(x 2)^2*s*((x 0)⁻¹)^3*w*(x 0)^3/3 - 4*(x 2)^2*s*((x 0)⁻¹)^2*w*(x 0)^2/3 - 4*(x 2)^2*s*((x 0)⁻¹)*w*(x 0)/3 - (x 2)^2*s*w*(x 0) - 4*(x 2)^2*s*w/3 + 2*(x 2)^2*((x 0)⁻¹)^3*w*(x 0)^3/3 + 2*(x 2)^2*((x 0)⁻¹)^2*w*(x 0)^2/3 + 2*(x 2)^2*((x 0)⁻¹)*w*(x 0)/3 + (x 2)^2*w*(x 0) + 2*(x 2)^2*w/3 - 2*m*(x 3)^2*(x 0) - s^2*((x 0)⁻¹)^3*w*(x 0)^3/4 - s^2*((x 0)⁻¹)^2*w*(x 0)^2/4 - s^2*((x 0)⁻¹)*w*(x 0)/4 - s^2*((x 0)⁻¹)*(x 1)^4*(x 0)/12 - s^2*w/4 - s^2*(x 1)^4/12 - 2*s*(x 3)^2*w*(x 0)/3 - 2*s*(x 3)^2*(x 0)/3 + s*((x 0)⁻¹)^3*w*(x 0)^3/2 + s*((x 0)⁻¹)^2*w*(x 0)^2/2 + s*((x 0)⁻¹)*w*(x 0)/2 + s*((x 0)⁻¹)*(x 1)^4*(x 0)/6 + 2*s*w*(x 0)/3 + s*w/2 + s*(x 1)^4/6 + 2*(x 3)^2*w*(x 0)/3 + 2*(x 3)^2*(x 0)/3 - ((x 0)⁻¹)^3*w*(x 0)^3/4 - ((x 0)⁻¹)^2*w*(x 0)^2/4 - ((x 0)⁻¹)*w*(x 0)/4 - ((x 0)⁻¹)*(x 1)^4*(x 0)/12 - 2*w*(x 0)/3 - w/4 - (x 1)^4/12) * (mul_inv_cancel₀ hx)

def affineSystem (s w L m : ℂ) : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![liftTerm ((s - 1)^2/3) 0 3 0 2 +
    liftTerm ((s - 1)^2/3) 0 3 0 0 +
    liftTerm (-s*(s - 1)) 0 2 0 0 +
    liftTerm (-2) 1 1 0 0 +
    liftTerm (s - 1) 1 0 0 2 +
    liftTerm (s + 1) 2 0 0 0 +
    liftTerm (1 - s) 1 0 0 0,
   liftTerm (-w*(s - 1)*(3*s + 1)/12) 5 0 0 0 +
    liftTerm (-(s - 1)^2/12) 0 4 0 0 +
    liftTerm (s*(s - 1)/3) 0 3 0 0 +
    liftTerm (1) 1 2 0 0 +
    liftTerm (-s - 1) 2 1 0 0 +
    liftTerm (-((1-s)/3+w*rowVariance (1-s)-m)) 1 0 0 4 +
    liftTerm (-(-24*L + 3*s^2*w - 2*s*w - 8*s - w - 4)/12) 3 0 0 0 +
    liftTerm (s - 1) 1 1 0 0 +
    liftTerm (-(s - 1)*(s + 1)/2) 2 0 0 0 +
    liftTerm (-(s - 1)/3) 1 0 0 0,
   liftTerm ((s - 1)^2/12) 0 4 0 0 +
    liftTerm (-w*(s - 1)*(3*s + 1)/6) 3 0 0 0 +
    liftTerm (s - 1) 1 1 0 0 +
    liftTerm (-2*((1-s)/3+w*rowVariance (1-s)-m)) 1 0 0 2 +
    liftTerm (-(s - 1)*(s + 1)/2) 2 0 0 0 +
    liftTerm (-2*(s - 1)/3) 1 0 0 0]

set_option maxHeartbeats 5000000 in
theorem affineSystem_degree (s w L m : ℂ) (i : Fin 3) :
    (affineSystem s w L m i).totalDegree ≤ (![5,5,4] : Fin 3 → ℕ) i := by
  fin_cases i <;> simp only [affineSystem,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.zero_eta,Fin.reduceFinMk]
  all_goals
    repeat' first | refine (totalDegree_add _ _).trans (max_le ?_ ?_) | exact liftTerm_bound _ _ _ _ _ _ (by decide)

set_option maxHeartbeats 4000000 in
theorem affineSystem_eval0 (s w L m : ℂ) (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) :
    eval x (affineSystem s w L m 0) = x 0 ^ 2 *
      (chartE .common s (x 0)⁻¹ (x 1/x 0) (x 2^2/x 0)) := by
  simp [affineSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  simp only [← one_div]
  field_simp [hx]
  ring

set_option maxHeartbeats 4000000 in
theorem affineSystem_eval1 (s w L m : ℂ) (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) :
    eval x (affineSystem s w L m 1) = x 0 ^ 3 *
      (chartA .common s (x 0)⁻¹ (x 1/x 0) + w*rowVariance (1-s)*(x 0^2+1) + 2*L - ((1-s)/3+w*rowVariance (1-s)-m)*(x 2^2/x 0)^2) := by
  simp [affineSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination (-m*(x 2)^4*((x 0)⁻¹)*(x 0)^2 - m*(x 2)^4*(x 0) - s^2*(x 2)^4*((x 0)⁻¹)*w*(x 0)^2/4 - s^2*(x 2)^4*w*(x 0)/4 + s^2*((x 0)⁻¹)^3*(x 1)^4*(x 0)^3/12 + s^2*((x 0)⁻¹)^2*(x 1)^4*(x 0)^2/12 - s^2*((x 0)⁻¹)^2*(x 1)^3*(x 0)^2/3 + s^2*((x 0)⁻¹)*(x 1)^4*(x 0)/12 - s^2*((x 0)⁻¹)*(x 1)^3*(x 0)/3 + s^2*(x 1)^4/12 - s^2*(x 1)^3/3 + s^2*(x 0)^2/2 + s*(x 2)^4*((x 0)⁻¹)*w*(x 0)^2/6 - s*(x 2)^4*((x 0)⁻¹)*(x 0)^2/3 + s*(x 2)^4*w*(x 0)/6 - s*(x 2)^4*(x 0)/3 - s*((x 0)⁻¹)^3*(x 1)^4*(x 0)^3/6 - s*((x 0)⁻¹)^2*(x 1)^4*(x 0)^2/6 + s*((x 0)⁻¹)^2*(x 1)^3*(x 0)^2/3 - s*((x 0)⁻¹)*(x 1)^4*(x 0)/6 + s*((x 0)⁻¹)*(x 1)^3*(x 0)/3 - s*((x 0)⁻¹)*(x 1)*(x 0)^2 + s*((x 0)⁻¹)*(x 0)^2/3 - s*(x 1)^4/6 + s*(x 1)^3/3 + s*(x 1)*(x 0)^2 - s*(x 1)*(x 0) + s*(x 0)/3 + (x 2)^4*((x 0)⁻¹)*w*(x 0)^2/12 + (x 2)^4*((x 0)⁻¹)*(x 0)^2/3 + (x 2)^4*w*(x 0)/12 + (x 2)^4*(x 0)/3 + ((x 0)⁻¹)^3*(x 1)^4*(x 0)^3/12 + ((x 0)⁻¹)^2*(x 1)^4*(x 0)^2/12 + ((x 0)⁻¹)*(x 1)^4*(x 0)/12 - ((x 0)⁻¹)*(x 1)^2*(x 0)^2 + ((x 0)⁻¹)*(x 1)*(x 0)^2 - ((x 0)⁻¹)*(x 0)^2/3 + (x 1)^4/12 - (x 1)^2*(x 0) + (x 1)*(x 0)^2 + (x 1)*(x 0) - (x 0)^2/2 - (x 0)/3) * (mul_inv_cancel₀ hx)

set_option maxHeartbeats 4000000 in
theorem affineSystem_eval2 (s w L m : ℂ) (x : Fin 3 → ℂ) (hx : x 0 ≠ 0) :
    eval x (affineSystem s w L m 2) = x 0 ^ 2 *
      (chartB .common s (x 0)⁻¹ (x 1/x 0) + 2*w*rowVariance (1-s)*x 0 - 2*((1-s)/3+w*rowVariance (1-s)-m)*(x 2^2/x 0)) := by
  simp [affineSystem,liftTerm,chartE,chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,inv_inv]
  linear_combination (-2*m*(x 2)^2*(x 0) - s^2*(x 2)^2*w*(x 0)/2 - s^2*((x 0)⁻¹)^3*(x 1)^4*(x 0)^3/12 - s^2*((x 0)⁻¹)^2*(x 1)^4*(x 0)^2/12 - s^2*((x 0)⁻¹)*(x 1)^4*(x 0)/12 - s^2*(x 1)^4/12 + s*(x 2)^2*w*(x 0)/3 - 2*s*(x 2)^2*(x 0)/3 + s*((x 0)⁻¹)^3*(x 1)^4*(x 0)^3/6 + s*((x 0)⁻¹)^2*(x 1)^4*(x 0)^2/6 + s*((x 0)⁻¹)*(x 1)^4*(x 0)/6 + s*(x 1)^4/6 - s*(x 1)*(x 0) + 2*s*(x 0)/3 + (x 2)^2*w*(x 0)/6 + 2*(x 2)^2*(x 0)/3 - ((x 0)⁻¹)^3*(x 1)^4*(x 0)^3/12 - ((x 0)⁻¹)^2*(x 1)^4*(x 0)^2/12 - ((x 0)⁻¹)*(x 1)^4*(x 0)/12 - (x 1)^4/12 + (x 1)*(x 0) - 2*(x 0)/3) * (mul_inv_cancel₀ hx)


#print axioms liftTerm
#print axioms liftTerm_bound
#print axioms commonSystem
#print axioms commonSystem_degree
#print axioms commonSystem_eval0
#print axioms commonSystem_eval1
#print axioms commonSystem_eval2
#print axioms commonSystem_eval3
#print axioms mixedSystem
#print axioms mixedSystem_degree
#print axioms mixedSystem_eval0
#print axioms mixedSystem_eval1
#print axioms mixedSystem_eval2
#print axioms mixedSystem_eval3
#print axioms affineSystem
#print axioms affineSystem_degree
#print axioms affineSystem_eval0
#print axioms affineSystem_eval1
#print axioms affineSystem_eval2

end
end MaisO51
