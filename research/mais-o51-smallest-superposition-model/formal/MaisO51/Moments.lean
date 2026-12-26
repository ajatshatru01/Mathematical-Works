import MaisO51.Scalar
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Truncated powers, the prediction moment and the target-prediction cross moment. -/
namespace MaisO51
open MeasureTheory Set Filter Topology
noncomputable section

variable {S a z b : ℝ}

def truncPow (n : ℕ) (t : ℝ) : ℝ := relu t ^ n

theorem trunc_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (truncPow (n+2)) (((n+2 : ℕ) : ℝ) * truncPow (n+1) t) t := by
  have left (h : t ≤ 0) : HasDerivWithinAt (truncPow (n+2))
      (((n+2 : ℕ) : ℝ) * truncPow (n+1) t) (Iic 0) t := by
    have he (x : ℝ) (hx : x ≤ 0) : truncPow (n+2) x = 0 := by
      simp [truncPow, relu, max_eq_right hx]
    simp only [truncPow, relu, max_eq_right h, zero_pow (Nat.succ_ne_zero n), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr he (he t h)
  have right (h : 0 ≤ t) : HasDerivWithinAt (truncPow (n+2))
      (((n+2 : ℕ) : ℝ) * truncPow (n+1) t) (Ici 0) t := by
    have he (x : ℝ) (hx : 0 ≤ x) : truncPow (n+2) x = x^(n+2) := by
      simp only [truncPow, relu, max_eq_left hx]
    have hd := (hasDerivAt_id' t).pow (n+2)
    rw [mul_one] at hd
    rw [show truncPow (n+1) t = t^(n+1) by simp [truncPow, relu, max_eq_left h]]
    exact hd.hasDerivWithinAt.congr he (he t h)
  rcases lt_trichotomy t 0 with h | h | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((left h.le).union (right h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

theorem trunc_C1 (n : ℕ) : ContDiff ℝ 1 (truncPow (n+2)) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (trunc_deriv n t).differentiableAt, ?_⟩
  rw [show deriv (truncPow (n+2)) = fun t => ((n+2 : ℕ) : ℝ) * truncPow (n+1) t from
    funext fun t => (trunc_deriv n t).deriv]
  unfold truncPow relu
  fun_prop

theorem trunc_integral (n : ℕ) (hz : z ≠ 0) (b : ℝ) :
    (∫ x in Icc (0 : ℝ) 1, truncPow (n+1) (b + z*x)) =
    (truncPow (n+2) (b+z) - truncPow (n+2) b) / (((n+2 : ℕ) : ℝ) * z) := by
  let F := fun x : ℝ => truncPow (n+2) (b+z*x) / (((n+2 : ℕ) : ℝ) * z)
  have hd (x : ℝ) : HasDerivAt F (truncPow (n+1) (b+z*x)) x := by
    have hi := ((hasDerivAt_id' x).const_mul z).const_add b
    have ht := ((trunc_deriv n (b+z*x)).comp x hi).div_const (((n+2 : ℕ) : ℝ) * z)
    convert ht using 1
    have hn : ((n+2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · simp [F, sub_div]
  · apply Continuous.intervalIntegrable
    unfold truncPow relu
    fun_prop

theorem trunc_square (ha : a ≠ 0) (hz : z ≠ 0) (b : ℝ) :
    (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, truncPow 2 (b+a*x+z*y)) =
      (truncPow 4 (b+a+z) - truncPow 4 (b+a) - truncPow 4 (b+z) + truncPow 4 b) /
        (12*a*z) := by
  have hi (u : ℝ) : Integrable (fun x => truncPow 3 (u + a*x))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    (by unfold truncPow relu; fun_prop : Continuous (fun x => truncPow 3 (u + a*x))).integrableOn_Icc
  simp_rw [trunc_integral 1 hz, show ∀ x : ℝ, b+a*x+z = b+z+a*x from fun x => by ring]
  rw [integral_div, integral_sub (hi (b+z)) (hi b), trunc_integral 2 ha, trunc_integral 2 ha]
  rw [show b+z+a = b+a+z by ring]
  norm_num
  ring

def predictionMoment (S a z b : ℝ) : ℝ :=
  ∫ xy, truncPow 2 (b+a*xy.1+z*xy.2) ∂jointLaw S

def crossMoment (S a z b : ℝ) : ℝ :=
  ∫ xy, xy.1 * relu (b+a*xy.1+z*xy.2) ∂jointLaw S

abbrev PowerTable := Fin 4 → ℕ → ℝ → ℝ

def truncatedTable : PowerTable := fun _ => truncPow

def momentFormula (T : PowerTable) (S a z b : ℝ) : ℝ :=
  S^2 * T 0 2 b +
  S*qVal S/3 * ((T 1 3 (b+a) - T 0 3 b) / a) +
  S*qVal S/(3*z) * (T 2 3 (b+z) - T 0 3 b) +
  qVal S^2/(12*z) * ((T 3 4 (b+a+z) - T 1 4 (b+a) - T 2 4 (b+z) + T 0 4 b) / a)

theorem prediction_formula (h0 : 0 < S) (h1 : S < 1) (ha : a ≠ 0) (hz : z ≠ 0) (b : ℝ) :
    predictionMoment S a z b = momentFormula truncatedTable S a z b := by
  unfold predictionMoment momentFormula truncatedTable
  rw [joint_decomposition h0 h1 (by unfold truncPow relu; fun_prop)]
  simp only [mul_zero, add_zero]
  rw [trunc_square ha hz, trunc_integral 1 hz, trunc_integral 1 ha]
  norm_num
  ring

theorem prediction_deriv (h0 : 0 < S) (h1 : S < 1) (a z b : ℝ) :
    HasDerivAt (fun t => predictionMoment S t z b) (2 * crossMoment S a z b) a := by
  let F := fun (t : ℝ) (u : ℝ × ℝ) => truncPow 2 (b+t*u.1+z*u.2)
  let D := fun (t : ℝ) (u : ℝ × ℝ) => 2 * (u.1 * relu (b+t*u.1+z*u.2))
  let B := fun u : ℝ × ℝ => 2 * (|u.1| * (|b+a*u.1+z*u.2| + |u.1|))
  have hf (t : ℝ) : Continuous (F t) := by unfold F truncPow relu; fun_prop
  have hd : Continuous (D a) := by unfold D relu; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have bound (u : ℝ × ℝ) (t : ℝ) (ht : t ∈ Metric.ball a 1) : ‖D t u‖ ≤ B u := by
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hm := mul_le_mul_of_nonneg_right ht.le (abs_nonneg u.1)
    rw [one_mul, ← abs_mul] at hm
    have he : |b+t*u.1+z*u.2| ≤ |b+a*u.1+z*u.2| + |u.1| := by
      rw [show b+t*u.1+z*u.2 = b+a*u.1+z*u.2+(t-a)*u.1 by ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl hm)
    have hr : |relu (b+t*u.1+z*u.2)| ≤ |b+t*u.1+z*u.2| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    unfold D B
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hr.trans he)
      (abs_nonneg _)) (by norm_num)
  have diff (u : ℝ × ℝ) (t : ℝ) : HasDerivAt (fun x => F x u) (D t u) t := by
    have hi := (((hasDerivAt_id' t).mul_const u.1).const_add b).add_const (z*u.2)
    have h := (trunc_deriv 0 (b+t*u.1+z*u.2)).comp t hi
    convert h using 1
    norm_num [D, truncPow]
    ring
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := a) (bound := B) (μ := jointLaw S) (ε := 1) one_pos
    (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    (joint_integrable h0 h1 (hf a)) hd.aestronglyMeasurable
    (Eventually.of_forall bound) (joint_integrable h0 h1 hb)
    (Eventually.of_forall fun u t _ => diff u t)).2
  unfold D at hh
  rw [integral_const_mul] at hh
  exact hh

theorem scalar_moments (h0 : 0 < S) (h1 : S < 1) (a z b : ℝ) :
    scalarLoss S a z b = qVal S / 3 + predictionMoment S a z b - 2 * crossMoment S a z b := by
  letI := inputLaw_probability h0 h1
  have hx := joint_integrable h0 h1 (f := fun u => u.1^2) (by fun_prop)
  have hm := joint_integrable h0 h1 (f := fun u => truncPow 2 (b+a*u.1+z*u.2))
    (by unfold truncPow relu; fun_prop)
  have hc := joint_integrable h0 h1 (f := fun u => u.1 * relu (b+a*u.1+z*u.2))
    (by unfold relu; fun_prop)
  have he : (∫ u, u.1^2 ∂jointLaw S) = qVal S / 3 := by
    rw [joint_condition_first h0 h1 (by fun_prop)]
    simp [input_second_moment h0 h1]
  have hsub : Integrable (fun u => u.1^2 + truncPow 2 (b+a*u.1+z*u.2)) (jointLaw S) := hx.add hm
  have hi (u : ℝ × ℝ) : (u.1 - relu (a*u.1+z*u.2+b))^2 =
      u.1^2 + truncPow 2 (b+a*u.1+z*u.2) - 2 * (u.1 * relu (b+a*u.1+z*u.2)) := by
    rw [show a*u.1+z*u.2+b = b+a*u.1+z*u.2 by ring]
    unfold truncPow
    ring
  unfold scalarLoss predictionMoment crossMoment
  simp_rw [hi]
  rw [integral_sub hsub (hc.const_mul 2), integral_add hx hm, integral_const_mul, he]

/-- The signal derivative treats z and b as independent of a. -/
def momentSlope (T : PowerTable) (S a z b : ℝ) : ℝ :=
  S*qVal S/3 * ((3*T 1 2 (b+a)*a - (T 1 3 (b+a) - T 0 3 b)) / a^2) +
  qVal S^2/(12*z) * (((4*T 3 3 (b+a+z) - 4*T 1 3 (b+a))*a -
    (T 3 4 (b+a+z) - T 1 4 (b+a) - T 2 4 (b+z) + T 0 4 b)) / a^2)

def lossFormula (T : PowerTable) (S a z b : ℝ) : ℝ :=
  qVal S / 3 + momentFormula T S a z b - momentSlope T S a z b

def PowerRule (T : PowerTable) : Prop :=
  ∀ (i : Fin 4) (n : ℕ) (s : ℝ),
    HasDerivAt (T i (n+2)) (((n+2 : ℕ) : ℝ) * T i (n+1) s) s

theorem momentFormula_deriv {T : PowerTable} (ht : PowerRule T) (ha : a ≠ 0) (S z b : ℝ) :
    HasDerivAt (fun t => momentFormula T S t z b) (momentSlope T S a z b) a := by
  have hi := hasDerivAt_id' a
  have h₁ := hi.const_add b
  have h₃ := h₁.add_const z
  have d₁ : HasDerivAt (fun t => T 1 3 (b+t)) (3*T 1 2 (b+a)) a := by
    convert (ht 1 1 (b+a)).comp a h₁ using 1
    norm_num
  have d₂ : HasDerivAt (fun t => T 1 4 (b+t)) (4*T 1 3 (b+a)) a := by
    convert (ht 1 2 (b+a)).comp a h₁ using 1
    norm_num
  have d₃ : HasDerivAt (fun t => T 3 4 (b+t+z)) (4*T 3 3 (b+a+z)) a := by
    convert (ht 3 2 (b+a+z)).comp a h₃ using 1
    norm_num
  have edge := (((d₁.sub_const (T 0 3 b)).div hi ha).const_mul (S*qVal S/3))
  have square := (((((d₃.sub d₂).sub_const (T 2 4 (b+z))).add_const
    (T 0 4 b)).div hi ha).const_mul (qVal S^2/(12*z)))
  have h := ((edge.const_add (S^2 * T 0 2 b)).add_const
    (S*qVal S/(3*z) * (T 2 3 (b+z) - T 0 3 b))).add square
  simp only [mul_one] at h
  exact h

theorem cross_formula (h0 : 0 < S) (h1 : S < 1) (ha : a ≠ 0) (hz : z ≠ 0) (b : ℝ) :
    2 * crossMoment S a z b = momentSlope truncatedTable S a z b := by
  have hr : PowerRule truncatedTable := fun _ n s => trunc_deriv n s
  have he : (fun t => predictionMoment S t z b) =ᶠ[𝓝 a]
      (fun t => momentFormula truncatedTable S t z b) := by
    filter_upwards [(isOpen_ne_fun continuous_id' (continuous_const (y := (0 : ℝ)))).mem_nhds ha] with t ht
    exact prediction_formula h0 h1 ht hz b
  exact (prediction_deriv h0 h1 a z b).unique
    ((momentFormula_deriv hr ha S z b).congr_of_eventuallyEq he)

theorem scalar_formula (h0 : 0 < S) (h1 : S < 1) (ha : a ≠ 0) (hz : z ≠ 0) (b : ℝ) :
    scalarLoss S a z b = lossFormula truncatedTable S a z b := by
  rw [scalar_moments h0 h1, prediction_formula h0 h1 ha hz, cross_formula h0 h1 ha hz]
  rfl

theorem scalar_signal_zero (h0 : 0 < S) (h1 : S < 1) (z b : ℝ) :
    scalarLoss S 0 z b = vVal S + ∫ y, (relu (b+z*y) - muVal S)^2 ∂inputLaw S := by
  letI := inputLaw_probability h0 h1
  rw [scalar_condition h0 h1]
  simp_rw [conditional_zero h0 h1]
  rw [integral_add (integrable_const _) (input_integrable h0 h1 (by unfold relu; fun_prop)),
    integral_const, measureReal_univ_eq_one, one_smul]

#print axioms truncPow
#print axioms trunc_deriv
#print axioms trunc_C1
#print axioms trunc_integral
#print axioms trunc_square
#print axioms predictionMoment
#print axioms crossMoment
#print axioms PowerTable
#print axioms truncatedTable
#print axioms momentFormula
#print axioms prediction_formula
#print axioms prediction_deriv
#print axioms scalar_moments
#print axioms momentSlope
#print axioms lossFormula
#print axioms PowerRule
#print axioms momentFormula_deriv
#print axioms cross_formula
#print axioms scalar_formula
#print axioms scalar_signal_zero

end
end MaisO51
