import MaisO51.Selection
namespace MaisO51
noncomputable section
open Set MeasureTheory Filter Topology
variable {S I l c : ℝ}


theorem slice_lower (h0 : 0 < S) (h1 : S < 1) (a r b d : ℝ)
    (hd : 0 ≤ d) (hu : d ≤ 1) (g : ℝ → ℝ) (hg : Continuous g)
    (he : ∀ x ∈ Icc d 1, g x ≤ ∫ y, (x-relu (a*x+r*y+b))^2 ∂inputLaw S) :
    qVal S * (∫ x in d..1, g x) ≤ scalarLoss S a r b := by
  letI := inputLaw_probability h0 h1
  let f (z : ℝ × ℝ) := (z.1-relu (a*z.1+r*z.2+b))^2
  let F (x : ℝ) := ∫ y, f (x,y) ∂inputLaw S
  have hf : Continuous f := by unfold f relu; fun_prop
  have hi : Integrable f ((inputLaw S).prod (inputLaw S)) := joint_integrable h0 h1 hf
  have hF : Integrable F (inputLaw S) := hi.integral_prod_left
  have hn (x) : 0 ≤ F x := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ ∫ z, f z ∂jointLaw S
  rw [joint_condition_first h0 h1 hf,input_integral h0 h1 hF]
  apply le_add_of_nonneg_of_le (mul_nonneg h0.le (hn 0))
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ qVal S from sub_nonneg.mpr h1.le)
  have hi' : IntegrableOn F (Icc 0 1) := by
    unfold inputLaw at hF
    exact (integrable_smul_measure (by simp [ENNReal.ofReal_eq_zero,show 0 < qVal S from sub_pos.mpr h1,
      not_le.mpr (show 0 < qVal S from sub_pos.mpr h1)]) ENNReal.ofReal_ne_top).mp
        (integrable_add_measure.mp hF).2
  rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
  have hs := Icc_subset_Icc hd (le_refl (1 : ℝ))
  apply le_trans _ (setIntegral_mono_set hi' (ae_of_all _ hn) (Eventually.of_forall hs))
  exact setIntegral_mono_on (hg.integrableOn_Icc) (hi'.mono_set hs) measurableSet_Icc he

theorem live_slice (h0 : 0 < S) (h1 : S < 1) (x a r b : ℝ)
    (h : |r| ≤ a*x+b) :
    r^2*vVal S ≤ ∫ y, (x-relu (a*x+r*y+b))^2 ∂inputLaw S := by
  have he : (∫ y, (x-relu (a*x+r*y+b))^2 ∂inputLaw S) =
      ∫ y, ((-r)*y+(x-a*x-b))^2 ∂inputLaw S := by
    rw [input_integral h0 h1 (input_integrable h0 h1 (by unfold relu; fun_prop)),
      input_integral h0 h1 (input_integrable h0 h1 (by fun_prop))]
    have e (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
        (x-relu (a*x+r*y+b))^2 = ((-r)*y+(x-a*x-b))^2 := by
      have hh := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg r)
      have hl := mul_le_mul_of_nonneg_right (neg_abs_le r) hy.1
      rw [relu,max_eq_left (by linarith)]
      ring
    rw [e 0 ⟨le_rfl,zero_le_one⟩]
    congr 2
    exact setIntegral_congr_fun measurableSet_Icc (fun y hy => e y hy)
  rw [he,input_integral h0 h1 (input_integrable h0 h1 (by fun_prop)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,affine_square_integral]
  unfold vVal muVal qVal
  nlinarith only [sq_nonneg (x-a*x-b-r*((1-S)/2))]

theorem strong_slice (h0 : 0 < S) (h1 : S < 1) {a r b d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hu : d ≤ 1) (h : |r| ≤ a*d+b) :
    qVal S*(1-d)*r^2*vVal S ≤ scalarLoss S a r b := by
  have e := slice_lower h0 h1 a r b d hd hu (fun _ => r^2*vVal S) continuous_const
    (fun x hx => live_slice h0 h1 x a r b
      (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 ha) _)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at e
  linarith

def sliceMass (r : ℝ) := min 1 (4*r^2)

theorem pair_lower (x a r b y : ℝ) :
    sliceMass r * min (x^2) (1/18) ≤
      (x-relu (a*x+r*y+b))^2 + (x-relu (a*x+r*(y+2/3)+b))^2 := by
  have hn : 0 ≤ sliceMass r := le_min zero_le_one (by positivity)
  have hu : sliceMass r * min (x^2) (1/18) ≤ x^2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans
      (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
  by_cases h : a*x+r*y+b ≤ 0
  · rw [relu,max_eq_right h,sub_zero]
    exact hu.trans (le_add_of_nonneg_right (sq_nonneg _))
  by_cases k : a*x+r*(y+2/3)+b ≤ 0
  · rw [relu,relu,max_eq_right k,sub_zero]
    exact hu.trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [relu,relu,max_eq_left (le_of_not_ge h),max_eq_left (le_of_not_ge k)]
  have hm := (mul_le_mul_of_nonneg_left (min_le_right (x^2) (1/18)) hn).trans
    (mul_le_mul_of_nonneg_right (show sliceMass r ≤ 4*r^2 from min_le_right _ _) (by norm_num))
  linarith only [hm,sq_nonneg ((x-(a*x+r*y+b))+(x-(a*x+r*(y+2/3)+b)))]

theorem pair_integral (x a r b : ℝ) :
    (1/3)*(sliceMass r * min (x^2) (1/18)) ≤
      ∫ y in (0:ℝ)..1, (x-relu (a*x+r*y+b))^2 := by
  let f (y : ℝ) := (x-relu (a*x+r*y+b))^2
  have hf : Continuous f := by unfold f relu; fun_prop
  have hi (u v : ℝ) := hf.intervalIntegrable u v (μ := volume)
  have hh := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1/3 by norm_num)
    (intervalIntegrable_const) ((hi _ _).add ((hf.comp (continuous_id'.add
      (continuous_const (y := (2:ℝ)/3)))).intervalIntegrable _ _)) (fun y _ => pair_lower x a r b y)
  change (∫ _ in (0:ℝ)..1/3, sliceMass r * min (x^2) (1/18)) ≤
    ∫ y in (0:ℝ)..1/3, f y + f (y+2/3) at hh
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add (hi _ _) ((show Continuous (fun y => f (y+2/3)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right f,zero_add,show (1:ℝ)/3+2/3=1 by norm_num] at hh
  have hn := intervalIntegral.integral_nonneg_of_forall (f := f) (μ := volume)
    (show (1:ℝ)/3 ≤ 2/3 by norm_num) (fun y => sq_nonneg _)
  change _ ≤ ∫ y in (0:ℝ)..1, f y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2/3)) (hi _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1/3)) (hi _ _)]
  linarith

theorem min_square_integral :
    (∫ x in (0:ℝ)..1, min (x^2) (1/18)) = (1-Real.sqrt 2/9)/18 := by
  let d := Real.sqrt 2/6
  have hd : 0 ≤ d := by unfold d; positivity
  have h2 : d^2 = 1/18 := by unfold d; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hu : d ≤ 1 := by nlinarith
  have hf : Continuous (fun x : ℝ => min (x^2) (1/18)) := by fun_prop
  have hA : (∫ x in (0:ℝ)..d, min (x^2) (1/18)) = ∫ x in (0:ℝ)..d, x^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    exact fun x hx => min_eq_left ((pow_le_pow_left₀ hx.1 hx.2 2).trans h2.le)
  have hB : (∫ x in d..1, min (x^2) (1/18)) = ∫ _ in d..1, (1:ℝ)/18 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    exact fun x hx => min_eq_right (h2.ge.trans (pow_le_pow_left₀ hd hx.1 2))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 d)
    (hf.intervalIntegrable d 1),hA,hB,integral_pow,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
  rw [show d^3 = d*(1/18) by rw [← h2]; ring]
  unfold d
  ring

theorem interference_bound (h0 : 0 < S) (h1 : S < 1) (a r b : ℝ) :
    (qVal S)^2 * (1-Real.sqrt 2/9)/54 * sliceMass r ≤ scalarLoss S a r b := by
  let g (x : ℝ) := qVal S * (1/3 * (sliceMass r * min (x^2) (1/18)))
  have h (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
      g x ≤ ∫ y, (x-relu (a*x+r*y+b))^2 ∂inputLaw S := by
    rw [input_integral h0 h1 (input_integrable h0 h1 (by unfold relu; fun_prop)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact le_add_of_nonneg_of_le (mul_nonneg h0.le (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (pair_integral x a r b) (sub_nonneg.mpr h1.le))
  apply le_trans _ (slice_lower h0 h1 a r b 0 le_rfl zero_le_one g (by unfold g; fun_prop) h)
  unfold g
  simp only [intervalIntegral.integral_const_mul,min_square_integral]
  exact le_of_eq (by ring)

#print axioms slice_lower
#print axioms live_slice
#print axioms strong_slice
#print axioms sliceMass
#print axioms pair_lower
#print axioms pair_integral
#print axioms min_square_integral
#print axioms interference_bound

end
end MaisO51
