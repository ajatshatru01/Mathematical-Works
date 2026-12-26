import MaisO51.ShiftReflection
import MaisO51.PositiveBarrier

/-! At an optimal positive-interference bias, reflect the unmatched ends of the uniform window. -/
namespace MaisO51
open Set Filter MeasureTheory Topology
noncomputable section

variable {S a b d t : ℝ}

def windowArea (f : ℝ → ℝ) (b : ℝ) : ℝ := ∫ x in (0:ℝ)..b, f x

theorem window_sub {f : ℝ → ℝ} (h : Continuous f) (l r : ℝ) :
    (∫ x in l..r, f x) = windowArea f r - windowArea f l := by
  unfold windowArea
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 l) (h.intervalIntegrable l r))

theorem window_deriv {f : ℝ → ℝ} (h : Continuous f) (l : ℝ) :
    HasDerivAt (windowArea f) (f l) l :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 l)
    (h.stronglyMeasurableAtFilter volume _) h.continuousAt

theorem scalar_window (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : t ≠ 0) (b : ℝ) :
    scalarLoss S a t b = S*conditionalLoss S a b + qVal S/t *
      (windowArea (conditionalLoss S a) (b+t) - windowArea (conditionalLoss S a) b) := by
  have hc := conditional_continuous h0 h1 ha.le
  have h : Continuous (fun y => conditionalLoss S a (b+t*y)) :=
    hc.comp (show Continuous (fun y : ℝ => b+t*y) by fun_prop)
  rw [scalar_condition h0 h1,input_integral h0 h1 (input_integrable h0 h1 h),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_mul _ ht,window_sub hc]
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul,div_eq_mul_inv,mul_assoc]

def BiasMin (S a t b : ℝ) : Prop := ∀ r, scalarLoss S a t b ≤ scalarLoss S a t r

theorem bias_balance (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hm : BiasMin S a t b) :
    S*(2*residual S a b) + qVal S/t*(conditionalLoss S a (b+t) - conditionalLoss S a b) = 0 := by
  have hc := conditional_continuous h0 h1 ha.le
  have h := (window_deriv hc (b+t)).comp b ((hasDerivAt_id' b).add_const t)
  rw [mul_one] at h
  have hd := ((conditional_deriv h0 h1 ha b).const_mul S).add
    ((h.sub (window_deriv hc b)).const_mul (qVal S/t))
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  apply Eventually.of_forall
  intro r
  have k := hm r
  rw [scalar_window h0 h1 ha ht.ne',scalar_window h0 h1 ha ht.ne' r] at k
  exact k

theorem matched_endpoint (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hm : BiasMin S a t b) (hb : -a < b) :
    ∃ d, b < d ∧ bestShift S a ≤ d ∧ d < b+t ∧
      conditionalLoss S a d = conditionalLoss S a b := by
  have hc := conditional_continuous h0 h1 ha.le
  have he := bias_balance h0 h1 ha ht hm
  have hq : 0 < qVal S/t := div_pos (sub_pos.mpr h1) ht
  have hu : StrictMonoOn (conditionalLoss S a) (Ici (bestShift S a)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
    rw [interior_Ici]
    intro x hx
    rw [(conditional_deriv h0 h1 ha x).deriv]
    exact mul_pos (by norm_num) (residual_pos h0 h1 ha hx)
  have hl : StrictAntiOn (conditionalLoss S a) (Icc (-a) (bestShift S a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(conditional_deriv h0 h1 ha x).deriv]
    exact mul_neg_of_pos_of_neg (by norm_num) (residual_neg h0 h1 ha hx.1 hx.2)
  have hbt : b < b+t := by linarith
  have left : b < bestShift S a := by
    by_contra! h
    have hp : 0 ≤ residual S a b := by
      rcases h.eq_or_lt with e | e
      · rw [← e,residual_best h0 h1 ha]
      · exact (residual_pos h0 h1 ha e).le
    have hh := hu (mem_Ici.mpr h) (mem_Ici.mpr (h.trans hbt.le)) hbt
    exact (add_pos_of_nonneg_of_pos (mul_nonneg h0.le (mul_nonneg (by norm_num) hp))
      (mul_pos hq (sub_pos.mpr hh))).ne' he
  have rise : conditionalLoss S a b < conditionalLoss S a (b+t) := by
    have hn := mul_neg_of_pos_of_neg h0
      (mul_neg_of_pos_of_neg (show (0:ℝ) < 2 by norm_num) (residual_neg h0 h1 ha hb left))
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hq.le
    linarith only [hn,he]
  have hr : bestShift S a ≤ b+t := by
    by_contra! h
    exact (hl ⟨hb.le,left.le⟩ ⟨hb.le.trans hbt.le,h.le⟩ hbt).asymm rise
  have hm' := hl ⟨hb.le,left.le⟩ ⟨hb.le.trans left.le,le_rfl⟩ left
  obtain ⟨d,⟨hd,k⟩,e⟩ := intermediate_value_Icc hr hc.continuousOn
    (show conditionalLoss S a b ∈ Icc _ _ from ⟨hm'.le,rise.le⟩)
  refine ⟨d,left.trans_le hd,hd,k.lt_of_ne ?_,e⟩
  rintro rfl
  exact rise.ne e.symm

theorem compare_windows (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (hd : b < d) (hk : bestShift S a ≤ d) (hr : d < b+t)
    (he : conditionalLoss S a d = conditionalLoss S a b) :
    scalarLoss S a (-t) d ≤ scalarLoss S a t b ∧
    (b < 0 → scalarLoss S a (-t) d < scalarLoss S a t b) := by
  let H := conditionalLoss S a
  let w := b+t-d
  have hw : 0 < w := sub_pos.mpr hr
  have hc : Continuous H := conditional_continuous h0 h1 ha.le
  let f := fun u => H (b-u)
  let g := fun u => H (d+u)
  have hf : Continuous f := hc.comp (show Continuous (fun u : ℝ => b-u) by fun_prop)
  have hg : Continuous g := hc.comp (show Continuous (fun u : ℝ => d+u) by fun_prop)
  have hl : ∀ u ∈ Icc 0 w, f u ≤ g u := by
    intro u hu
    rcases hu.1.eq_or_lt with e | e
    · subst u
      simpa [f,g,H] using he.symm.le
    · exact (reflect_conditional h0 h1 ha hb hd hk he e).1
  have le := intervalIntegral.integral_mono_on (μ := volume) hw.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hl
  have lt (hn : b < 0) : (∫ u in (0:ℝ)..w, f u) < ∫ u in (0:ℝ)..w, g u :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hw
      hf.continuousOn hg.continuousOn (fun u hu => hl u ⟨hu.1.le,hu.2⟩)
      ⟨w,⟨hw.le,le_rfl⟩,(reflect_conditional h0 h1 ha hb hd hk he hw).2 hn⟩
  have eq : scalarLoss S a t b - scalarLoss S a (-t) d =
      qVal S/t*((∫ u in (0:ℝ)..w, g u) - ∫ u in (0:ℝ)..w, f u) := by
    unfold f g
    rw [intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
      add_zero,sub_zero,show d+w = b+t by unfold w; ring,
      show b-w = d+ -t by unfold w; ring,window_sub hc,window_sub hc,
      scalar_window h0 h1 ha ht.ne',scalar_window h0 h1 ha (neg_ne_zero.mpr ht.ne'),he]
    unfold H
    ring
  have hq : 0 < qVal S/t := div_pos (sub_pos.mpr h1) ht
  exact ⟨sub_nonneg.mp (eq.symm ▸ mul_nonneg hq.le (sub_nonneg.mpr le)),
    fun hn => sub_pos.mp (eq.symm ▸ mul_pos hq (sub_pos.mpr (lt hn)))⟩

theorem positive_bias_comparison (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hm : BiasMin S a t b) (hv : scalarLoss S a t b ≤ vVal S) :
    ∃ d, scalarLoss S a (-t) d ≤ scalarLoss S a t b ∧
      (b < 0 → scalarLoss S a (-t) d < scalarLoss S a t b) := by
  have hb : -a < b := lt_of_not_ge fun h => (not_le.mpr (positive_barrier h0 h1 ha ht h)) hv
  obtain ⟨d,hd,hk,hr,e⟩ := matched_endpoint h0 h1 ha ht hm hb
  exact ⟨d,compare_windows h0 h1 ha ht hb hd hk hr e⟩

#print axioms windowArea
#print axioms window_sub
#print axioms window_deriv
#print axioms scalar_window
#print axioms BiasMin
#print axioms bias_balance
#print axioms matched_endpoint
#print axioms compare_windows
#print axioms positive_bias_comparison

end
end MaisO51
