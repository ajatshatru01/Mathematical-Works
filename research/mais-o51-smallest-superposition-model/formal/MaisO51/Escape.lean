import MaisO51.WinnerCount
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace MaisO51
noncomputable section

variable {s w C H K U : ℂ}

theorem linear_escape {d : ℂ} (hd : d ≠ 0) (hc : C ≠ d)
    (P : d - C*U^2 = 0) (Q : 2*d - 2*C*U = 0) : False := by
  have e : d * (1-U) = 0 := by linear_combination P - U/2 * Q
  have eu := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)
  apply hc
  rw [← eu] at Q
  linear_combination -Q/2

theorem mixed_positive (S W : ℝ) (hs : 0 < S) (ht : S < 1) (hw : 0 < W) :
    (6*(S : ℂ)/((S : ℂ)-1))^4 + 6*(1/2 - (S : ℂ)/2)^2*(W : ℂ) ≠ 0 := by
  have hh : 0 < (6*S/(S-1))^4 + 6*(1/2 - S/2)^2*W := by
    have hn : S - 1 ≠ 0 := sub_ne_zero.mpr ht.ne
    positivity
  simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    using Complex.ofReal_ne_zero.mpr hh.ne'

theorem escape1 (ht : s ≠ 1) (hc : C ≠ (1-s)/3)
    (_E : (U - 1)*(s - 1) = 0)
    (_F : U*(s - 1)*(K^3*s - K^3 + 3)/3 = 0)
    (P : -(3*C*U^2 + s - 1)/3 = 0)
    (Q : -2*(3*C*U + s - 1)/3 = 0) : False := by
  apply linear_escape (U := U) (div_ne_zero (sub_ne_zero.mpr ht.symm) (by norm_num)) hc
  · linear_combination P
  · linear_combination Q

theorem escape2 (ht : s ≠ 1) (hc : C ≠ (1-s)/3)
    (_E : -(s - 1)*(H^2*s - U + 1) = 0)
    (_F : U*(s - 1)*(K^3*s - K^3 + 3)/3 = 0)
    (P : -(3*C*U^2 + s - 1)/3 = 0)
    (Q : -2*(3*C*U + s - 1)/3 = 0) : False := by
  apply linear_escape (U := U) (div_ne_zero (sub_ne_zero.mpr ht.symm) (by norm_num)) hc
  · linear_combination P
  · linear_combination Q

theorem escape3 (hc : C ≠ 0) (hu : U ≠ 0)
    (E : H^2*(s - 1)*(H*U*s - H*U - 3*s)/3 = 0)
    (_F : U*(s - 1)*(K^3*s - K^3 + 3)/3 = 0)
    (P : (-3*C*U^2 + H^3*s^2 - H^3*s)/3 = 0)
    (Q : (-24*C*U + H^4*s^2 - 2*H^4*s + H^4)/12 = 0) : False := by
  have z : 5*C*U^2/3 = 0 := by linear_combination P + H/3*E - 4*U/3*Q
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc)
    (pow_ne_zero _ hu)) (by norm_num)) z

theorem escape4 (hs : s ≠ 0) (ht : s ≠ 1) (hh : H ≠ 0)
    (E : H^2*(s - 1)*(H*s - H - 3*s)/3 = 0)
    (_F : K^3*(U + 1)*(s - 1)^2/3 = 0)
    (P : -H^3*(s - 1)*(H*s - H - 4*s)/12 = 0)
    (_Q : (H^4 + K^4*w)*(s - 1)^2/12 = 0) : False := by
  have z : -s*(1-s)*H^3/12 = 0 := by linear_combination P + H/4*E
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs)
    (sub_ne_zero.mpr ht.symm)) (pow_ne_zero _ hh)) (by norm_num)) z

theorem escape5 (ht : s ≠ 1) (hc : C ≠ (1-s)/3)
    (_E : (U - 1)*(s - 1) = 0)
    (_F : U*(s - 1)*(K*s - K + 1) = 0)
    (P : -(3*C*U^2 + s - 1)/3 = 0)
    (Q : -2*(3*C*U + s - 1)/3 = 0) : False := by
  apply linear_escape (U := U) (div_ne_zero (sub_ne_zero.mpr ht.symm) (by norm_num)) hc
  · linear_combination P
  · linear_combination Q

theorem escape6 (ht : s ≠ 1) (hc : C ≠ (1-s)/3)
    (_E : -(s - 1)*(H^2*s - U + 1) = 0)
    (_F : U*(s - 1)*(K*s - K + 1) = 0)
    (P : -(3*C*U^2 + s - 1)/3 = 0)
    (Q : -2*(3*C*U + s - 1)/3 = 0) : False := by
  apply linear_escape (U := U) (div_ne_zero (sub_ne_zero.mpr ht.symm) (by norm_num)) hc
  · linear_combination P
  · linear_combination Q

theorem escape7 (hc : C ≠ 0) (hu : U ≠ 0)
    (E : H^2*(s - 1)*(H*U*s - H*U - 3*s)/3 = 0)
    (_F : U*(s - 1)*(K*s - K + 1) = 0)
    (P : (-3*C*U^2 + H^3*s^2 - H^3*s)/3 = 0)
    (Q : (-24*C*U + H^4*s^2 - 2*H^4*s + H^4)/12 = 0) : False := by
  have z : 5*C*U^2/3 = 0 := by linear_combination P + H/3*E - 4*U/3*Q
  exact (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc)
    (pow_ne_zero _ hu)) (by norm_num)) z

theorem escape8 (S W : ℝ) (hS : 0 < S) (ht : S < 1) (hW : 0 < W)
    (es : s = S) (ew : w = W) (hh : H ≠ 0) (hk : K ≠ 0)
    (E : H^2*(s - 1)*(H*U*s - H*U + H*s - H - 3*s)/3 = 0)
    (F : K*(s - 1)*(-K + U*s - U) = 0)
    (P : -(s - 1)*(H^4*s - H^4 - 4*H^3*s - 4*K^3*w)/12 = 0)
    (Q : (H^4 + 6*K^2*w)*(s - 1)^2/12 = 0) : False := by
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (by rw [es]; exact_mod_cast ht.ne)
  have z : (1+2*U) * (H^4*(s-1)^2/12) = 0 := by
    linear_combination 3*P + H*E + w*K*F - 2*U*Q
  have u : U = -(1/2) := by
    have e := (mul_eq_zero.mp z).resolve_right (div_ne_zero (mul_ne_zero
      (pow_ne_zero _ hh) (pow_ne_zero _ hn)) (by norm_num))
    linear_combination e/2
  rw [u] at E F
  have e := (mul_eq_zero.mp (div_eq_zero_iff.mp E |>.resolve_right (by norm_num))).resolve_left
    (mul_ne_zero (pow_ne_zero _ hh) hn)
  have he : H = 6*s/(s-1) := by
    apply (eq_div_iff hn).mpr
    linear_combination 2*e
  have k := (mul_eq_zero.mp F).resolve_left (mul_ne_zero hk hn)
  have ke : K = 1/2 - s/2 := by linear_combination -k
  have q := (mul_eq_zero.mp (div_eq_zero_iff.mp Q |>.resolve_right (by norm_num))).resolve_right
    (pow_ne_zero _ hn)
  rw [he,ke,es,ew] at q
  exact mixed_positive S W hS ht hW q

theorem escape9 (hd : -(3*s^2*w - 2*s*w - w)/12 ≠ 0)
    (hc : C ≠ -(3*s^2*w - 2*s*w - w)/12)
    (_E : U*(s - 1)*(H^3*s - H^3 + 3)/3 = 0)
    (P : -(12*C*U^2 + 3*s^2*w - 2*s*w - w)/12 = 0)
    (Q : -(12*C*U + 3*s^2*w - 2*s*w - w)/6 = 0) : False := by
  apply linear_escape (U := U) hd hc
  · linear_combination P
  · linear_combination Q

#print axioms linear_escape
#print axioms mixed_positive
#print axioms escape1
#print axioms escape2
#print axioms escape3
#print axioms escape4
#print axioms escape5
#print axioms escape6
#print axioms escape7
#print axioms escape8
#print axioms escape9

end
end MaisO51
