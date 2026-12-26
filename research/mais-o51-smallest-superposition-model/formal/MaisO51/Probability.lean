import MaisO51.Targets
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The mixed input law, its moments and the original joint expectation. -/
namespace MaisO51
open MeasureTheory ProbabilityTheory Set
noncomputable section

variable {S : ℝ}

theorem inputLaw_probability (h0 : 0 < S) (h1 : S < 1) :
    IsProbabilityMeasure (inputLaw S) := by
  constructor
  have hq : 0 ≤ qVal S := sub_nonneg.mpr h1.le
  simp only [inputLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h0.le hq]
  simp [qVal]

theorem jointLaw_probability (h0 : 0 < S) (h1 : S < 1) :
    IsProbabilityMeasure (jointLaw S) := by
  letI := inputLaw_probability h0 h1
  unfold jointLaw
  infer_instance

theorem inputLaw_atom (S : ℝ) : inputLaw S {0} = ENNReal.ofReal S := by
  simp [inputLaw, Measure.restrict_apply, Measure.dirac_apply, smul_eq_mul]

theorem inputLaw_restrict (S : ℝ) : (inputLaw S).restrict (Icc 0 1) = inputLaw S := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change inputLaw S (Icc 0 1)ᶜ = 0
  simp [inputLaw, Measure.restrict_apply measurableSet_Icc.compl, Measure.dirac_apply,
    smul_eq_mul]

theorem input_integrable (h0 : 0 < S) (h1 : S < 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (inputLaw S) := by
  letI := inputLaw_probability h0 h1
  rw [← inputLaw_restrict S]
  exact hf.integrableOn_Icc

theorem joint_integrable (h0 : 0 < S) (h1 : S < 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f (jointLaw S) := by
  letI := inputLaw_probability h0 h1
  unfold jointLaw
  rw [← inputLaw_restrict S, Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem input_integral (h0 : 0 < S) (h1 : S < 1) {f : ℝ → ℝ}
    (hf : Integrable f (inputLaw S)) :
    (∫ x, f x ∂inputLaw S) = S * f 0 + qVal S * ∫ x in Icc (0 : ℝ) 1, f x := by
  have hq : 0 ≤ qVal S := sub_nonneg.mpr h1.le
  unfold inputLaw at hf ⊢
  obtain ⟨ha, hu⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure ha hu, integral_smul_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal hq]
  rfl

theorem input_moment (h0 : 0 < S) (h1 : S < 1) (n : ℕ) (hn : n ≠ 0) :
    (∫ x, x ^ n ∂inputLaw S) = qVal S / (n + 1 : ℝ) := by
  rw [input_integral h0 h1 (input_integrable h0 h1 (continuous_id'.pow n)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [zero_pow hn, div_eq_mul_inv]

theorem input_mean (h0 : 0 < S) (h1 : S < 1) :
    (∫ x, x ∂inputLaw S) = muVal S := by
  simpa [muVal, one_add_one_eq_two] using input_moment h0 h1 1 one_ne_zero

theorem input_second_moment (h0 : 0 < S) (h1 : S < 1) :
    (∫ x, x ^ 2 ∂inputLaw S) = qVal S / 3 := by
  have h := input_moment h0 h1 2 (by decide)
  norm_num at h
  exact h

theorem input_variance (h0 : 0 < S) (h1 : S < 1) :
    (∫ x, (x - muVal S)^2 ∂inputLaw S) = vVal S := by
  letI := inputLaw_probability h0 h1
  have hsq := input_integrable h0 h1 (continuous_id'.pow 2)
  have hx := (input_integrable h0 h1 continuous_id').const_mul (2 * muVal S)
  simp_rw [show ∀ x : ℝ, (x - muVal S)^2 = x^2 - 2 * muVal S * x + muVal S ^ 2
    from fun x => by ring]
  have hd : Integrable (fun x : ℝ => x^2 - 2 * muVal S * x) (inputLaw S) := hsq.sub hx
  rw [integral_add hd (integrable_const _), integral_sub hsq hx, integral_const_mul,
    integral_const, measureReal_univ_eq_one, one_smul, input_mean h0 h1, input_second_moment h0 h1]
  unfold vVal
  ring

theorem firstError_continuous (z : Config) : Continuous (firstError z) := by
  unfold firstError relu
  fun_prop

theorem secondError_continuous (z : Config) : Continuous (secondError z) := by
  unfold secondError relu
  fun_prop

theorem reconstruction_continuous (I : ℝ) (z : Config) : Continuous (reconstruction I z) :=
  (firstError_continuous z).add (continuous_const.mul (secondError_continuous z))

theorem reconstruction_measurable (I : ℝ) (z : Config) : Measurable (reconstruction I z) :=
  (reconstruction_continuous I z).measurable

theorem probability_target : ProbabilityTarget := by
  intro S h0 h1
  exact ⟨inputLaw_probability h0 h1, jointLaw_probability h0 h1,
    input_integrable h0 h1 continuous_id', input_integrable h0 h1 (continuous_id'.pow 2),
    input_mean h0 h1, input_second_moment h0 h1, input_variance h0 h1,
    fun z => ⟨joint_integrable h0 h1 (firstError_continuous z),
      joint_integrable h0 h1 (secondError_continuous z),
      fun I => joint_integrable h0 h1 (reconstruction_continuous I z)⟩⟩

theorem joint_marginals (h0 : 0 < S) (h1 : S < 1) :
    (jointLaw S).map Prod.fst = inputLaw S ∧ (jointLaw S).map Prod.snd = inputLaw S := by
  letI := inputLaw_probability h0 h1
  unfold jointLaw
  exact ⟨Measure.fst_prod, Measure.snd_prod⟩

theorem joint_independent (h0 : 0 < S) (h1 : S < 1) :
    IndepFun Prod.fst Prod.snd (jointLaw S) := by
  letI := jointLaw_probability h0 h1
  apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable).mpr
  obtain ⟨hx, hy⟩ := joint_marginals h0 h1
  rw [hx, hy]
  exact Measure.map_id

section Transfer
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ}

theorem independent_jointLaw (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P)
    (hx : P.map X = inputLaw S) (hy : P.map Y = inputLaw S) :
    P.map (fun ω => (X ω, Y ω)) = jointLaw S := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hi, hx, hy]
  rfl

theorem independent_loss (p : Parameters) (z : Config) (h0 : 0 < p.S) (h1 : p.S < 1)
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y P)
    (hx : P.map X = inputLaw p.S) (hy : P.map Y = inputLaw p.S) :
    Integrable (fun ω => reconstruction p.I z (X ω, Y ω)) P ∧
    (∫ ω, reconstruction p.I z (X ω, Y ω) ∂P) + penalty p.lam z = loss p z := by
  have hm := (hX.prodMk hY).aemeasurable (μ := P)
  have h := joint_integrable h0 h1 (reconstruction_continuous p.I z)
  unfold loss
  rw [← independent_jointLaw hX hY hi hx hy] at h ⊢
  exact ⟨h.comp_aemeasurable hm, congrArg (· + penalty p.lam z)
    (integral_map hm (reconstruction_measurable p.I z).aestronglyMeasurable).symm⟩

end Transfer

theorem joint_condition_first (h0 : 0 < S) (h1 : S < 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ xy, f xy ∂jointLaw S) = ∫ x, ∫ y, f (x, y) ∂inputLaw S ∂inputLaw S := by
  letI := inputLaw_probability h0 h1
  exact integral_prod f (joint_integrable h0 h1 hf)

theorem joint_condition_second (h0 : 0 < S) (h1 : S < 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ xy, f xy ∂jointLaw S) = ∫ y, ∫ x, f (x, y) ∂inputLaw S ∂inputLaw S := by
  letI := inputLaw_probability h0 h1
  exact integral_prod_symm f (joint_integrable h0 h1 hf)

/-- Keep the atom, the two oriented edges and the square separate. -/
theorem joint_decomposition (h0 : 0 < S) (h1 : S < 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ xy, f xy ∂jointLaw S) =
      S ^ 2 * f (0, 0) +
      S * qVal S * (∫ y in Icc (0 : ℝ) 1, f (0, y)) +
      S * qVal S * (∫ x in Icc (0 : ℝ) 1, f (x, 0)) +
      qVal S ^ 2 * (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, f (x, y)) := by
  letI := inputLaw_probability h0 h1
  have hj : Integrable f ((inputLaw S).prod (inputLaw S)) := joint_integrable h0 h1 hf
  have hu : Integrable f ((volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have he : Integrable (fun x : ℝ => f (x, 0)) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (hf.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc
  have hinner (x : ℝ) : (∫ y, f (x, y) ∂inputLaw S) =
      S * f (x, 0) + qVal S * (∫ y in Icc (0 : ℝ) 1, f (x, y)) :=
    input_integral h0 h1 (input_integrable h0 h1 (hf.comp (continuous_const.prodMk continuous_id)))
  rw [joint_condition_first h0 h1 hf, input_integral h0 h1 hj.integral_prod_left]
  simp_rw [hinner]
  rw [integral_add (he.const_mul S) (hu.integral_prod_left.const_mul (qVal S)),
    integral_const_mul, integral_const_mul]
  ring

/-- Extending the positive moment formula to zero would drop the atom. -/
theorem input_zeroth_moment (h0 : 0 < S) (h1 : S < 1) :
    (∫ x, x ^ (0 : ℕ) ∂inputLaw S) = 1 ∧
    (∫ x, x ^ (0 : ℕ) ∂inputLaw S) ≠ qVal S / (0 + 1 : ℝ) := by
  letI := inputLaw_probability h0 h1
  have h : (∫ x, x ^ (0 : ℕ) ∂inputLaw S) = 1 := by
    simp only [pow_zero, integral_const, measureReal_univ_eq_one, one_smul]
  refine ⟨h, ?_⟩
  rw [h, zero_add, div_one]
  unfold qVal
  linarith

#print axioms inputLaw_probability
#print axioms jointLaw_probability
#print axioms inputLaw_atom
#print axioms inputLaw_restrict
#print axioms input_integrable
#print axioms joint_integrable
#print axioms input_integral
#print axioms input_moment
#print axioms input_mean
#print axioms input_second_moment
#print axioms input_variance
#print axioms firstError_continuous
#print axioms secondError_continuous
#print axioms reconstruction_continuous
#print axioms reconstruction_measurable
#print axioms probability_target
#print axioms joint_marginals
#print axioms joint_independent
#print axioms independent_jointLaw
#print axioms independent_loss
#print axioms joint_condition_first
#print axioms joint_condition_second
#print axioms joint_decomposition
#print axioms input_zeroth_moment

end
end MaisO51
