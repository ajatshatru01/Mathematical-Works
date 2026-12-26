import MaisO51.Scalar

/-! Reflection about two equal-loss endpoints of the conditional error. -/
namespace MaisO51
open Set
noncomputable section
variable {S a b d u : ℝ}

def bend (S a : ℝ) : ℝ := qVal S * (a+1) / (2*a^2)

theorem bend_pos (h1 : S < 1) (ha : 0 < a) : 0 < bend S a := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  unfold bend
  positivity

theorem residual_hinge (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (hb : -a ≤ b) :
    residual S a b = b+(a-1)*muVal S + S*relu (-b) + bend S a * relu (-b)^2 := by
  rcases le_total 0 b with h | h
  · rw [residual_live h0 h1 ha h,relu,max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [residual_middle h0 h1 ha hb h,relu,max_eq_left (neg_nonneg.mpr h)]
    unfold bend muVal qVal
    field_simp
    ring

theorem conditional_hinge (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (hb : -a ≤ b) :
    conditionalLoss S a b = (1-a)^2*vVal S + (b+(a-1)*muVal S)^2 -
      S*relu (-b)^2 - 2/3*bend S a*relu (-b)^3 := by
  rcases le_total 0 b with h | h
  · rw [conditional_live h0 h1 ha.le h,relu,max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [conditional_middle h0 h1 ha hb h,relu,max_eq_left (neg_nonneg.mpr h)]
    unfold middleLoss vVal bend muVal qVal
    field_simp
    ring

theorem balanced_slopes (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hb : -a ≤ b) (hd : b < d) (he : conditionalLoss S a d = conditionalLoss S a b) :
    0 ≤ residual S a b + residual S a d ∧
    (b < 0 → 0 < residual S a b + residual S a d) := by
  have hp := sub_pos.mpr hd
  have hc := bend_pos h1 ha
  have hk := hb.trans hd.le
  have aux : 0 ≤ (d-b)*(residual S a b + residual S a d) ∧
      (b < 0 → 0 < (d-b)*(residual S a b + residual S a d)) := by
    rw [residual_hinge h0 h1 ha hb,residual_hinge h0 h1 ha hk]
    rw [conditional_hinge h0 h1 ha hk,conditional_hinge h0 h1 ha hb] at he
    unfold relu at he ⊢
    rcases lt_or_ge b 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h.le)] at he ⊢
      rcases le_total d 0 with k | k
      · rw [max_eq_left (neg_nonneg.mpr k)] at he ⊢
        have eq : (d-b)*((b+(a-1)*muVal S + S*(-b) + bend S a*(-b)^2) +
            (d+(a-1)*muVal S + S*(-d) + bend S a*(-d)^2)) = bend S a*(d-b)^3/3 := by
          linear_combination he
        rw [eq]
        exact ⟨by positivity,fun _ => by positivity⟩
      · rw [max_eq_right (neg_nonpos.mpr k)] at he ⊢
        have eq : (d-b)*((b+(a-1)*muVal S + S*(-b) + bend S a*(-b)^2) +
            (d+(a-1)*muVal S + S*0 + bend S a*0^2)) =
            S*(-b)*d + bend S a*(-b)^2*(d+(-b)/3) := by
          linear_combination he
        rw [eq]
        have hn := neg_pos.mpr h
        exact ⟨by positivity,fun _ => by positivity⟩
    · rw [max_eq_right (neg_nonpos.mpr h),
        max_eq_right (neg_nonpos.mpr (h.trans hd.le))] at he ⊢
      refine ⟨le_of_eq ?_,fun k => False.elim (not_lt.mpr h k)⟩
      linear_combination -he
  exact ⟨(mul_nonneg_iff_of_pos_left hp).mp aux.1,
    fun h => (mul_pos_iff_of_pos_left hp).mp (aux.2 h)⟩

theorem outward_hinges (hd : b ≤ d) (hu : 0 ≤ u) :
    relu (-b) + relu (-d) ≤ relu (-(b-u)) + relu (-(d+u)) ∧
    relu (-b)^2 + relu (-d)^2 ≤ relu (-(b-u))^2 + relu (-(d+u))^2 := by
  unfold relu
  rcases le_total 0 b with h | h
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_right (neg_nonpos.mpr (h.trans hd))]
    have h₁ : 0 ≤ max (-(b-u)) 0 := le_max_right _ _
    have h₂ : 0 ≤ max (-(d+u)) 0 := le_max_right _ _
    constructor <;> nlinarith
  rw [max_eq_left (neg_nonneg.mpr h),max_eq_left (show 0 ≤ -(b-u) by linarith)]
  rcases le_total 0 d with k | k
  · rw [max_eq_right (neg_nonpos.mpr k),max_eq_right (show -(d+u) ≤ 0 by linarith)]
    constructor <;> nlinarith
  rw [max_eq_left (neg_nonneg.mpr k)]
  rcases le_total (d+u) 0 with l | l
  · rw [max_eq_left (neg_nonneg.mpr l)]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hu]
  · rw [max_eq_right (neg_nonpos.mpr l)]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hu,
      mul_nonneg l (show 0 ≤ u-d by linarith)]

theorem outward_slopes (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hb : -a < b) (hd : b < d) (hk : bestShift S a ≤ d)
    (he : conditionalLoss S a d = conditionalLoss S a b) (hu : 0 < u) :
    0 ≤ residual S a (b-u) + residual S a (d+u) ∧
    (b < 0 → 0 < residual S a (b-u) + residual S a (d+u)) := by
  rcases le_total (b-u) (-a) with h | h
  · rw [residual_dead h0 h1 ha.le h,zero_add]
    have hp := residual_pos h0 h1 ha (show bestShift S a < d+u by linarith)
    exact ⟨hp.le,fun _ => hp⟩
  have hi : residual S a b + residual S a d ≤ residual S a (b-u) + residual S a (d+u) := by
    obtain ⟨r,t⟩ := outward_hinges hd.le hu.le
    rw [residual_hinge h0 h1 ha hb.le,residual_hinge h0 h1 ha (hb.le.trans hd.le),
      residual_hinge h0 h1 ha h,residual_hinge h0 h1 ha (show -a ≤ d+u by linarith)]
    linarith only [mul_le_mul_of_nonneg_left r h0.le,
      mul_le_mul_of_nonneg_left t (bend_pos h1 ha).le]
  obtain ⟨r,t⟩ := balanced_slopes h0 h1 ha hb.le hd he
  exact ⟨r.trans hi,fun hneg => (t hneg).trans_le hi⟩

theorem reflect_conditional (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hb : -a < b) (hd : b < d) (hk : bestShift S a ≤ d)
    (he : conditionalLoss S a d = conditionalLoss S a b) (hu : 0 < u) :
    conditionalLoss S a (b-u) ≤ conditionalLoss S a (d+u) ∧
    (b < 0 → conditionalLoss S a (b-u) < conditionalLoss S a (d+u)) := by
  let f := fun t => conditionalLoss S a (d+t) - conditionalLoss S a (b-t)
  have h (t : ℝ) : HasDerivAt f
      (2*residual S a (d+t)*1 - 2*residual S a (b-t)*(-1)) t :=
    ((conditional_deriv h0 h1 ha (d+t)).comp t ((hasDerivAt_id' t).const_add d)).sub
      ((conditional_deriv h0 h1 ha (b-t)).comp t ((hasDerivAt_id' t).const_sub b))
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope f _ hu
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  obtain ⟨w,z⟩ := outward_slopes h0 h1 ha hb hd hk he hv.1
  simp only [f,add_zero,sub_zero,he,sub_self] at eq
  have r := (eq_div_iff hu.ne').mp eq
  constructor
  · linarith only [r,mul_nonneg w hu.le]
  · intro hn
    linarith only [r,mul_pos (z hn) hu]

#print axioms bend
#print axioms bend_pos
#print axioms residual_hinge
#print axioms conditional_hinge
#print axioms balanced_slopes
#print axioms outward_hinges
#print axioms outward_slopes
#print axioms reflect_conditional

end
end MaisO51
