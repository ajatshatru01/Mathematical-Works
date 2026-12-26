import MaisO51.SignExclusion

/-! Stationary biases and the partial derivative at fixed bias. -/
namespace MaisO51
open Set Filter MeasureTheory Topology
noncomputable section

variable {S a b t : ℝ}

def BiasBalance (S a t b : ℝ) : Prop :=
  S*(2*residual S a b) + qVal S/t*(conditionalLoss S a b - conditionalLoss S a (b-t)) = 0

theorem negative_window (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : t ≠ 0) (b : ℝ) :
    scalarLoss S a (-t) b = S*conditionalLoss S a b + qVal S/t *
      (windowArea (conditionalLoss S a) b - windowArea (conditionalLoss S a) (b-t)) := by
  rw [scalar_window h0 h1 ha (neg_ne_zero.mpr ht),sub_eq_add_neg b]
  ring

theorem negative_bias_deriv (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t) (b : ℝ) :
    HasDerivAt (scalarLoss S a (-t))
      (S*(2*residual S a b) + qVal S/t*(conditionalLoss S a b - conditionalLoss S a (b-t))) b := by
  have hc := conditional_continuous h0 h1 ha.le
  have h := (window_deriv hc (b-t)).comp b ((hasDerivAt_id' b).sub_const t)
  rw [mul_one] at h
  have hd := ((conditional_deriv h0 h1 ha b).const_mul S).add
    (((window_deriv hc b).sub h).const_mul (qVal S/t))
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (negative_window h0 h1 ha ht.ne'))

theorem optimal_balance (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hm : BiasMin S a (-t) b) : BiasBalance S a t b :=
  (show IsLocalMin (scalarLoss S a (-t)) b from Eventually.of_forall hm).hasDerivAt_eq_zero
    (negative_bias_deriv h0 h1 ha ht b)

theorem conditional_fall (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    {x y : ℝ} (hxy : x < y) (hy : y ≤ bestShift S a) (hl : -a < y) :
    conditionalLoss S a y < conditionalLoss S a x := by
  have h : StrictAntiOn (conditionalLoss S a) (Icc (-a) (bestShift S a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (conditional_continuous h0 h1 ha.le).continuousOn
    rw [interior_Icc]
    intro u hu
    rw [(conditional_deriv h0 h1 ha u).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (residual_neg h0 h1 ha hu.1 hu.2)
  rcases le_total (-a) x with hx | hx
  · exact h ⟨hx,hxy.le.trans hy⟩ ⟨hl.le,hy⟩ hxy
  · rw [conditional_dead h0 h1 ha.le hx,← conditional_dead h0 h1 ha.le (le_refl (-a))]
    exact h ⟨le_rfl,hl.le.trans hy⟩ ⟨hl.le,hy⟩ hl

theorem conditional_rise (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) :
    StrictMonoOn (conditionalLoss S a) (Ici (bestShift S a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (conditional_continuous h0 h1 ha.le).continuousOn
  rw [interior_Ici]
  intro u hu
  rw [(conditional_deriv h0 h1 ha u).deriv]
  exact mul_pos (by norm_num) (residual_pos h0 h1 ha hu)

theorem bias_window (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (he : BiasBalance S a t b) :
    bestShift S a < b ∧ b-t < bestShift S a ∧ conditionalLoss S a b < conditionalLoss S a (b-t) := by
  have hq : 0 < qVal S/t := div_pos (sub_pos.mpr h1) ht
  unfold BiasBalance at he
  have hbt : b-t < b := by linarith
  have left : bestShift S a < b := by
    by_contra! h
    have hn : residual S a b ≤ 0 := by
      rcases h.eq_or_lt with e | e
      · rw [e,residual_best h0 h1 ha]
      · exact (residual_neg h0 h1 ha hb e).le
    have hh := conditional_fall h0 h1 ha hbt h hb
    linarith only [he,mul_nonpos_of_nonneg_of_nonpos h0.le hn,
      mul_neg_of_pos_of_neg hq (sub_neg.mpr hh)]
  have rise : conditionalLoss S a b < conditionalLoss S a (b-t) := by
    by_contra! h
    linarith only [he,mul_pos h0 (residual_pos h0 h1 ha left),
      mul_nonneg hq.le (sub_nonneg.mpr h)]
  refine ⟨left,?_,rise⟩
  by_contra! h
  exact rise.asymm (conditional_rise h0 h1 ha h left.le hbt)

theorem live_of_budget (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hv : scalarLoss S a (-t) b ≤ vVal S) : -a < b := by
  by_contra! h
  have hc := conditional_continuous h0 h1 ha.le
  have e : (∫ u in b-t..b, conditionalLoss S a u) = ∫ _ in b-t..b, qVal S/3 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : b-t ≤ b)]
    exact fun _ hu => conditional_dead h0 h1 ha.le (hu.2.trans h)
  rw [negative_window h0 h1 ha ht.ne',← window_sub hc,e,intervalIntegral.integral_const,
    smul_eq_mul,conditional_dead h0 h1 ha.le h] at hv
  have eq : S*(qVal S/3)+qVal S/t*((b-(b-t))*(qVal S/3)) = qVal S/3 := by
    unfold qVal
    field_simp
    ring
  rw [eq,vVal] at hv
  have hp : 0 < muVal S := half_pos (sub_pos.mpr h1)
  linarith [sq_pos_of_pos hp]

theorem interference_positive (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (he : BiasBalance S a t b) :
    0 < deriv (fun u => scalarLoss S a (-u) b) t := by
  obtain ⟨hl,hr,hgap⟩ := bias_window h0 h1 ha ht hb he
  let H := conditionalLoss S a
  have hc : Continuous H := conditional_continuous h0 h1 ha.le
  have hbt : b-t < b := by linarith
  have cmp : ∀ x ∈ Ioc (b-t) b, H x ≤ H (b-t) := by
    intro x hx
    rcases le_total x (bestShift S a) with h | h
    · rcases lt_or_ge (-a) x with k | k
      · exact (conditional_fall h0 h1 ha hx.1 h k).le
      · unfold H
        rw [conditional_dead h0 h1 ha.le k,conditional_dead h0 h1 ha.le (hx.1.le.trans k)]
    · exact ((conditional_rise h0 h1 ha).monotoneOn h hl.le hx.2).trans hgap.le
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (g := fun _ => H (b-t)) hbt hc.continuousOn continuousOn_const cmp
    ⟨b,⟨hbt.le,le_rfl⟩,hgap⟩
  rw [window_sub hc,intervalIntegral.integral_const,smul_eq_mul,
    show b-(b-t) = t by ring] at hi
  have hw := (window_deriv hc (b-t)).comp t ((hasDerivAt_id' t).const_sub b)
  have hd := (((hasDerivAt_const t (qVal S)).div (hasDerivAt_id' t) ht.ne').mul
    (hw.const_sub (windowArea H b))).const_add (S*H b)
  have hh := hd.congr_of_eventuallyEq (f₁ := fun u => scalarLoss S a (-u) b)
    (by filter_upwards [Ioi_mem_nhds ht] with u hu
        exact negative_window h0 h1 ha (show 0 < u from hu).ne' b)
  rw [hh.deriv]
  have hq : 0 < qVal S := sub_pos.mpr h1
  have hpos := mul_pos hq (sub_pos.mpr hi)
  simp only [id_eq, Function.comp_apply]
  field_simp
  linarith only [mul_pos hpos ht]

#print axioms BiasBalance
#print axioms negative_window
#print axioms negative_bias_deriv
#print axioms optimal_balance
#print axioms conditional_fall
#print axioms conditional_rise
#print axioms bias_window
#print axioms live_of_budget
#print axioms interference_positive

end
end MaisO51
