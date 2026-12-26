import MaisO51.Reduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The conditional squared error, its active residual and its exact minimum. -/
namespace MaisO51
open MeasureTheory Set Filter
noncomputable section

variable {S a s : ℝ}

def bestShift (S a : ℝ) : ℝ :=
  if a ≤ 1 then (1 - a) * muVal S else -a * (a - 1) / (a + 1)

def scalarFloor (S a : ℝ) : ℝ :=
  if a ≤ 1 then (1 - a)^2 * vVal S else qVal S * (a - 1)^2 / (3 * (a + 1)^2)

def residual (S a s : ℝ) : ℝ :=
  ∫ x, {y : ℝ | 0 < a * y + s}.indicator (fun y => (a - 1) * y + s) x ∂inputLaw S

def middleLoss (S a s : ℝ) : ℝ :=
  qVal S * ((a - 1)^2 / 3 + (a - 1) * s + s^2 + (a + 1) * s^3 / (3 * a^2))

theorem affine_square_integral (d b l u : ℝ) :
    (∫ x in l..u, (d * x + b)^2) =
      d^2 * ((u^3 - l^3) / 3) + 2*d*b * ((u^2 - l^2) / 2) + (u-l)*b^2 := by
  have h : ∀ x : ℝ, (d * x + b)^2 = d^2 * x^2 + 2*d*b * x + b^2 := by
    intro x
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_id, intervalIntegral.integral_const]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem conditional_integral (h0 : 0 < S) (h1 : S < 1) (a s : ℝ) :
    conditionalLoss S a s = S * (relu s)^2 +
      qVal S * ∫ x in (0 : ℝ)..1, (x - relu (a*x+s))^2 := by
  unfold conditionalLoss
  rw [input_integral h0 h1 (input_integrable h0 h1 (by unfold relu; fun_prop)),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  simp

theorem conditional_dead (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (hs : s ≤ -a) :
    conditionalLoss S a s = qVal S / 3 := by
  have he : (∫ x in (0 : ℝ)..1, (x - relu (a*x+s))^2) = ∫ x in (0 : ℝ)..1, x^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have ht : a*x+s ≤ 0 := by nlinarith [hx.2]
    simp [relu, max_eq_right ht]
  rw [conditional_integral h0 h1, he, integral_pow]
  norm_num [relu, max_eq_right (show s ≤ 0 by linarith)]
  ring

theorem conditional_live (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    conditionalLoss S a s = (1-a)^2 * vVal S + (s - (1-a) * muVal S)^2 := by
  have he : (∫ x in (0 : ℝ)..1, (x - relu (a*x+s))^2) =
      ∫ x in (0 : ℝ)..1, ((1-a)*x + -s)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp only [relu]
    rw [max_eq_left (add_nonneg (mul_nonneg ha hx.1) hs)]
    ring
  rw [conditional_integral h0 h1, he, affine_square_integral, relu, max_eq_left hs]
  unfold vVal muVal qVal
  ring

theorem conditional_middle (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hl : -a ≤ s) (hu : s ≤ 0) : conditionalLoss S a s = middleLoss S a s := by
  let t := -s/a
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hu) ha.le
  have ht' : t ≤ 1 := (div_le_one ha).mpr (by linarith)
  let f := fun x : ℝ => (x - relu (a*x+s))^2
  have hc : Continuous f := by unfold f relu; fun_prop
  have left : (∫ x in (0 : ℝ)..t, f x) = ∫ x in (0 : ℝ)..t, x^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro x hx
    have he := (le_div_iff₀ ha).mp hx.2
    simp [f, relu, max_eq_right (show a*x+s ≤ 0 by linarith)]
  have right : (∫ x in t..1, f x) = ∫ x in t..1, ((1-a)*x + -s)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht']
    intro x hx
    have he := (div_le_iff₀ ha).mp hx.1
    dsimp only [f, relu]
    rw [max_eq_left (show 0 ≤ a*x+s by linarith)]
    ring
  rw [conditional_integral h0 h1, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1), left, right, integral_pow,
    affine_square_integral, relu, max_eq_right hu]
  unfold middleLoss t
  norm_num
  left
  field_simp
  ring

theorem residual_integral (h0 : 0 < S) (h1 : S < 1) (a s : ℝ) :
    residual S a s = S * relu s +
      qVal S * ∫ x in Ioc (0 : ℝ) 1 ∩ {y | 0 < a*y+s}, (a-1)*x+s := by
  have hm : MeasurableSet {y : ℝ | 0 < a*y+s} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hi := input_integrable h0 h1 (f := fun y => (a-1)*y+s) (by fun_prop)
  unfold residual
  rw [input_integral h0 h1 (hi.indicator hm), integral_Icc_eq_integral_Ioc, setIntegral_indicator hm]
  by_cases hs : 0 < s
  · simp [Set.indicator, hs, relu, max_eq_left hs.le]
  · simp [Set.indicator, hs, relu, max_eq_right (le_of_not_gt hs)]

theorem residual_dead (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (hs : s ≤ -a) :
    residual S a s = 0 := by
  have he : Ioc (0 : ℝ) 1 ∩ {y | 0 < a*y+s} = ∅ := by
    apply subset_empty_iff.mp
    rintro x ⟨⟨_, hx⟩, hx'⟩
    change 0 < a*x+s at hx'
    nlinarith
  rw [residual_integral h0 h1, he]
  simp [relu, max_eq_right (show s ≤ 0 by linarith)]

theorem residual_affine (a s l : ℝ) (hl : l ≤ 1) :
    (∫ x in Ioc l 1, (a-1)*x+s) = (a-1)*((1-l^2)/2)+(1-l)*s := by
  rw [← intervalIntegral.integral_of_le hl, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  · simp
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem residual_live (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (hs : 0 ≤ s) :
    residual S a s = s + (a-1)*muVal S := by
  have he : Ioc (0 : ℝ) 1 ∩ {y | 0 < a*y+s} = Ioc 0 1 :=
    inter_eq_left.mpr (fun x hx => add_pos_of_pos_of_nonneg (mul_pos ha hx.1) hs)
  rw [residual_integral h0 h1, he, residual_affine _ _ _ zero_le_one, relu, max_eq_left hs]
  unfold muVal qVal
  ring

theorem residual_middle (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hl : -a ≤ s) (hu : s ≤ 0) :
    residual S a s = qVal S * (a+s) * (a*(a-1)+(a+1)*s) / (2*a^2) := by
  have ht : 0 ≤ -s/a := div_nonneg (neg_nonneg.mpr hu) ha.le
  have ht' : -s/a ≤ 1 := (div_le_one ha).mpr (by linarith)
  have he : Ioc (0 : ℝ) 1 ∩ {y | 0 < a*y+s} = Ioc (-s/a) 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_setOf_eq]
    constructor
    · rintro ⟨⟨_, hx⟩, hx'⟩
      exact ⟨(div_lt_iff₀ ha).mpr (by linarith), hx⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨ht.trans_lt hx, hx'⟩, by linarith [(div_lt_iff₀ ha).mp hx]⟩
  rw [residual_integral h0 h1, he, residual_affine _ _ _ ht', relu, max_eq_right hu]
  field_simp
  ring

theorem conditional_deriv (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (s : ℝ) :
    HasDerivAt (conditionalLoss S a) (2 * residual S a s) s := by
  have hd (hs : s ≤ -a) :
      HasDerivWithinAt (conditionalLoss S a) (2 * residual S a s) (Iic (-a)) s := by
    rw [residual_dead h0 h1 ha.le hs, mul_zero]
    exact (hasDerivAt_const s (qVal S / 3)).hasDerivWithinAt.congr
      (fun _ hx => conditional_dead h0 h1 ha.le hx) (conditional_dead h0 h1 ha.le hs)
  have hm (hl : -a ≤ s) (hu : s ≤ 0) :
      HasDerivWithinAt (conditionalLoss S a) (2 * residual S a s) (Icc (-a) 0) s := by
    have h : HasDerivAt (middleLoss S a) (2 * residual S a s) s := by
      have hi := hasDerivAt_id' s
      have hq := ((((hi.const_mul (a-1)).const_add ((a-1)^2 / 3)).add (hi.pow 2)).add
        (((hi.pow 3).const_mul (a+1)).div_const (3*a^2))).const_mul (qVal S)
      rw [residual_middle h0 h1 ha hl hu]
      convert hq using 1
      norm_num
      field_simp
      ring
    exact h.hasDerivWithinAt.congr (fun _ hx => conditional_middle h0 h1 ha hx.1 hx.2)
      (conditional_middle h0 h1 ha hl hu)
  have hl (hs : 0 ≤ s) :
      HasDerivWithinAt (conditionalLoss S a) (2 * residual S a s) (Ici 0) s := by
    have h := (((hasDerivAt_id' s).sub_const ((1-a)*muVal S)).pow 2).const_add
      ((1-a)^2 * vVal S)
    rw [residual_live h0 h1 ha hs]
    have he : 2 * (s + (a-1)*muVal S) = (↑(2 : ℕ) : ℝ) * (s - (1-a)*muVal S)^(2-1 : ℕ)*1 := by
      norm_num
      ring
    rw [he]
    exact h.hasDerivWithinAt.congr (fun _ hx => conditional_live h0 h1 ha.le hx)
      (conditional_live h0 h1 ha.le hs)
  rcases lt_trichotomy s (-a) with h | h | h
  · exact (hd h.le).hasDerivAt (Iic_mem_nhds h)
  · apply ((hd h.le).union (hm h.ge (by linarith))).hasDerivAt
    rw [Iic_union_Icc (min_le_left _ _), max_eq_right (by linarith : -a ≤ 0)]
    exact Iic_mem_nhds (by linarith)
  rcases lt_trichotomy s 0 with ht | ht | ht
  · exact (hm h.le ht.le).hasDerivAt (Icc_mem_nhds h ht)
  · apply ((hm h.le ht.le).union (hl ht.ge)).hasDerivAt
    rw [Icc_union_Ici (le_max_right _ _), min_eq_left (by linarith : -a ≤ 0)]
    exact Ici_mem_nhds h
  · exact (hl ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem residual_continuous (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) :
    Continuous (residual S a) := by
  have hd : ContinuousOn (residual S a) (Iic (-a)) :=
    (continuous_const (y := (0 : ℝ))).continuousOn.congr
      (fun _ hx => residual_dead h0 h1 ha.le hx)
  have hm : ContinuousOn (residual S a) (Icc (-a) 0) := by
    apply ContinuousOn.congr (f := fun t => qVal S * (a+t) * (a*(a-1)+(a+1)*t) / (2*a^2))
    · exact (by fun_prop : Continuous (fun t => qVal S * (a+t) * (a*(a-1)+(a+1)*t) / (2*a^2))).continuousOn
    · exact fun _ hx => residual_middle h0 h1 ha hx.1 hx.2
  have hl : ContinuousOn (residual S a) (Ici 0) :=
    (continuous_id'.add continuous_const).continuousOn.congr (fun _ hx => residual_live h0 h1 ha hx)
  have h := (hd.union_isClosed isClosed_Iic isClosed_Icc hm)
  rw [Iic_union_Icc (min_le_left _ _), max_eq_right (neg_nonpos.mpr ha.le)] at h
  have hu := h.union_isClosed isClosed_Iic isClosed_Ici hl
  rw [Iic_union_Ici] at hu
  exact continuous_iff_continuousAt.mpr fun x => (hu x (mem_univ x)).continuousAt univ_mem

theorem conditional_C1 (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) :
    ContDiff ℝ 1 (conditionalLoss S a) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (conditional_deriv h0 h1 ha x).differentiableAt, ?_⟩
  rw [show deriv (conditionalLoss S a) = fun x => 2 * residual S a x from
    funext fun x => (conditional_deriv h0 h1 ha x).deriv]
  exact continuous_const.mul (residual_continuous h0 h1 ha)

theorem shift_range (ha : 1 < a) : -a < -a * (a-1) / (a+1) ∧ -a * (a-1) / (a+1) < 0 := by
  have h : 0 < a+1 := by linarith
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> nlinarith

theorem bestShift_active (h1 : S < 1) (ha : 0 < a) : -a < bestShift S a := by
  unfold bestShift
  split
  · rename_i h
    have hm : 0 < muVal S := half_pos (sub_pos.mpr h1)
    exact (neg_neg_of_pos ha).trans_le (mul_nonneg (sub_nonneg.mpr h) hm.le)
  · rename_i h
    exact (shift_range (lt_of_not_ge h)).1

theorem residual_neg (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hl : -a < s) (hs : s < bestShift S a) : residual S a s < 0 := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  by_cases h : a ≤ 1
  · rw [bestShift, if_pos h] at hs
    rcases lt_or_ge s 0 with hu | hu
    · rw [residual_middle h0 h1 ha hl.le hu.le]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        (mul_pos hq (by linarith)) (add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith))
          (mul_neg_of_pos_of_neg (by linarith) hu))) (by positivity)
    · rw [residual_live h0 h1 ha hu]
      linarith
  · have ht := (shift_range (lt_of_not_ge h)).2
    rw [bestShift, if_neg h] at hs
    rw [residual_middle h0 h1 ha hl.le (hs.trans ht).le]
    have he := (lt_div_iff₀ (show 0 < a+1 by linarith)).mp hs
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos hq (by linarith)) (by linarith)) (by positivity)

theorem residual_pos (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hs : bestShift S a < s) : 0 < residual S a s := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  have hm : 0 < muVal S := half_pos hq
  have hl := (bestShift_active h1 ha).trans hs
  by_cases h : a ≤ 1
  · rw [bestShift, if_pos h] at hs
    rw [residual_live h0 h1 ha ((mul_nonneg (sub_nonneg.mpr h) hm.le).trans hs.le)]
    linarith
  · rw [bestShift, if_neg h] at hs
    rcases le_total s 0 with hu | hu
    · rw [residual_middle h0 h1 ha hl.le hu]
      have he := (div_lt_iff₀ (show 0 < a+1 by linarith)).mp hs
      exact div_pos (mul_pos (mul_pos hq (by linarith)) (by linarith)) (by positivity)
    · rw [residual_live h0 h1 ha hu]
      exact add_pos_of_nonneg_of_pos hu (mul_pos (by linarith) hm)

theorem residual_best (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) :
    residual S a (bestShift S a) = 0 := by
  have hm : 0 < muVal S := half_pos (sub_pos.mpr h1)
  unfold bestShift
  split
  · rename_i h
    rw [residual_live h0 h1 ha (mul_nonneg (sub_nonneg.mpr h) hm.le)]
    ring
  · rename_i h
    obtain ⟨hl, hu⟩ := shift_range (lt_of_not_ge h)
    rw [residual_middle h0 h1 ha hl.le hu.le]
    have he : a * (a - 1) + (a + 1) * (-a * (a - 1) / (a + 1)) = 0 := by
      field_simp
      ring
    rw [he, mul_zero, zero_div]

theorem residual_zero_iff (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) :
    residual S a s = 0 ↔ s ≤ -a ∨ s = bestShift S a := by
  constructor
  · intro h
    rcases le_or_gt s (-a) with hs | hs
    · exact Or.inl hs
    right
    exact le_antisymm (le_of_not_gt fun ht => (residual_pos h0 h1 ha ht).ne' h)
      (le_of_not_gt fun ht => (residual_neg h0 h1 ha hs ht).ne h)
  · rintro (hs | rfl)
    · exact residual_dead h0 h1 ha.le hs
    · exact residual_best h0 h1 ha

theorem conditional_best (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) :
    conditionalLoss S a (bestShift S a) = scalarFloor S a := by
  have hm : 0 < muVal S := half_pos (sub_pos.mpr h1)
  unfold bestShift scalarFloor
  split
  · rename_i h
    rw [conditional_live h0 h1 ha (mul_nonneg (sub_nonneg.mpr h) hm.le)]
    ring
  · rename_i h
    obtain ⟨hl, hu⟩ := shift_range (lt_of_not_ge h)
    have hp : 0 < a := by linarith
    rw [conditional_middle h0 h1 hp hl.le hu.le]
    unfold middleLoss
    field_simp
    ring

theorem conditional_zero (h0 : 0 < S) (h1 : S < 1) (s : ℝ) :
    conditionalLoss S 0 s = vVal S + (relu s - muVal S)^2 := by
  rcases le_total 0 s with h | h
  · rw [conditional_live h0 h1 le_rfl h, relu, max_eq_left h]
    ring
  · rw [conditional_dead h0 h1 le_rfl (by simpa using h), relu, max_eq_right h]
    unfold vVal
    ring

theorem conditional_strict (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a)
    (hs : s ≠ bestShift S a) : scalarFloor S a < conditionalLoss S a s := by
  rcases ha.eq_or_lt with h | hp
  · subst a
    have hm : 0 < muVal S := half_pos (sub_pos.mpr h1)
    simp [bestShift] at hs
    have he : relu s ≠ muVal S := by
      rcases le_total 0 s with h | h
      · rwa [relu, max_eq_left h]
      · rw [relu, max_eq_right h]
        exact hm.ne
    rw [conditional_zero h0 h1]
    simpa [scalarFloor] using lt_add_of_pos_right (vVal S) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))
  have hc := (conditional_C1 h0 h1 hp).continuous
  have ht := bestShift_active h1 hp
  rw [← conditional_best h0 h1 ha]
  rcases lt_or_gt_of_ne hs with h | h
  · have hd : StrictAntiOn (conditionalLoss S a) (Icc (-a) (bestShift S a)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
      rw [interior_Icc]
      intro x hx
      rw [(conditional_deriv h0 h1 hp x).deriv]
      exact mul_neg_of_pos_of_neg (by norm_num) (residual_neg h0 h1 hp hx.1 hx.2)
    rcases le_total (-a) s with hl | hl
    · exact hd ⟨hl, h.le⟩ ⟨ht.le, le_rfl⟩ h
    · rw [conditional_dead h0 h1 ha hl, ← conditional_dead h0 h1 ha (le_refl (-a))]
      exact hd ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  · have hu : StrictMonoOn (conditionalLoss S a) (Ici (bestShift S a)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn
      rw [interior_Ici]
      intro x hx
      rw [(conditional_deriv h0 h1 hp x).deriv]
      exact mul_pos (by norm_num) (residual_pos h0 h1 hp hx)
    exact hu (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

theorem conditional_minimum (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (s : ℝ) :
    scalarFloor S a ≤ conditionalLoss S a s ∧
    (conditionalLoss S a s = scalarFloor S a ↔ s = bestShift S a) := by
  by_cases h : s = bestShift S a
  · rw [h, conditional_best h0 h1 ha]
    exact ⟨le_rfl, iff_of_true rfl rfl⟩
  have ht := conditional_strict h0 h1 ha h
  exact ⟨ht.le, iff_of_false ht.ne' h⟩

theorem scalarFloor_bounds (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) :
    scalarFloor S a < qVal S / 3 ∧
    vVal S * (relu (1-a))^2 ≤ scalarFloor S a ∧
    (scalarFloor S a = vVal S * (relu (1-a))^2 ↔ a ≤ 1) ∧
    (scalarFloor S a = 0 ↔ a = 1) := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  have hv := (vVal_bounds h0 h1).1
  have ht : -a ≠ bestShift S a := by
    rcases ha.eq_or_lt with h | h
    · subst a
      have hm : 0 < muVal S := half_pos hq
      simpa [bestShift] using hm.ne
    exact (bestShift_active h1 h).ne
  refine ⟨?_, ?_⟩
  · rw [← conditional_dead h0 h1 ha (le_refl (-a))]
    exact conditional_strict h0 h1 ha ht
  unfold scalarFloor relu
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h), mul_comm _ (vVal S)]
    refine ⟨le_rfl, iff_of_true rfl h, ?_⟩
    rw [mul_eq_zero, or_iff_right hv.ne', sq_eq_zero_iff, sub_eq_zero, eq_comm]
  · rename_i h
    have hp : 0 < a - 1 := sub_pos.mpr (lt_of_not_ge h)
    have hf : 0 < qVal S * (a - 1)^2 / (3 * (a + 1)^2) := by positivity
    rw [max_eq_right (by linarith : 1-a ≤ 0), zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact ⟨hf.le, iff_of_false hf.ne' h, iff_of_false hf.ne' (by linarith)⟩

/-- Positive variance rules out every nonconstant affine shift being constant a.e. -/
theorem affine_ae_constant (h0 : 0 < S) (h1 : S < 1) (b r t : ℝ) :
    (∀ᵐ y ∂inputLaw S, b + r*y = t) ↔ r = 0 ∧ b = t := by
  letI := inputLaw_probability h0 h1
  constructor
  · intro he
    by_cases hr : r = 0
    · obtain ⟨y, hy⟩ := he.exists
      exact ⟨hr, by simpa [hr] using hy⟩
    have hy : (fun y : ℝ => y) =ᵐ[inputLaw S] fun _ => (t-b)/r := by
      filter_upwards [he] with y h
      exact (eq_div_iff hr).mpr (by linarith)
    have hm := integral_congr_ae hy
    rw [input_mean h0 h1, integral_const, measureReal_univ_eq_one, one_smul] at hm
    have hz : (∫ y, (y - muVal S)^2 ∂inputLaw S) = ∫ _ : ℝ, (0 : ℝ) ∂inputLaw S := by
      apply integral_congr_ae
      filter_upwards [hy] with y h
      change y = (t-b)/r at h
      simp [h, hm]
    rw [input_variance h0 h1, integral_zero] at hz
    exact False.elim ((vVal_bounds h0 h1).1.ne' hz)
  · rintro ⟨rfl, rfl⟩
    simp

theorem conditional_continuous (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) :
    Continuous (conditionalLoss S a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [show conditionalLoss S 0 = fun s => vVal S + (relu s - muVal S)^2 from
      funext (conditional_zero h0 h1)]
    unfold relu
    fun_prop
  exact (conditional_C1 h0 h1 h).continuous

theorem scalar_minimum (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (r b : ℝ) :
    scalarFloor S a ≤ scalarLoss S a r b ∧
    (scalarLoss S a r b = scalarFloor S a ↔ r = 0 ∧ b = bestShift S a) := by
  letI := inputLaw_probability h0 h1
  let f := fun y => conditionalLoss S a (b + r*y)
  have hi : Integrable f (inputLaw S) :=
    input_integrable h0 h1 ((conditional_continuous h0 h1 ha).comp
      (show Continuous (fun y : ℝ => b + r*y) by fun_prop))
  have hc : Integrable (fun _ => scalarFloor S a) (inputLaw S) := integrable_const _
  have hl : (fun _ => scalarFloor S a) ≤ f :=
    fun y => (conditional_minimum h0 h1 ha (b + r*y)).1
  have hle := integral_mono hc hi hl
  have he := integral_eq_iff_of_ae_le hc hi (Eventually.of_forall hl)
  rw [integral_const, measureReal_univ_eq_one, one_smul] at hle he
  rw [scalar_condition h0 h1]
  refine ⟨hle, ?_⟩
  rw [eq_comm, he, ← affine_ae_constant h0 h1 b r (bestShift S a)]
  constructor
  · intro hx
    filter_upwards [hx] with y hy
    exact (conditional_minimum h0 h1 ha (b+r*y)).2.mp hy.symm
  · intro hx
    filter_upwards [hx] with y hy
    exact ((conditional_minimum h0 h1 ha (b+r*y)).2.mpr hy).symm

theorem scalar_strict (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) {r : ℝ} (hr : r ≠ 0) (b : ℝ) :
    scalarFloor S a < scalarLoss S a r b := by
  obtain ⟨hl, he⟩ := scalar_minimum h0 h1 ha r b
  exact lt_of_le_of_ne hl (fun h => hr (he.mp h.symm).1)

theorem scalar_lower (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (r b : ℝ) :
    vVal S * (relu (1-a))^2 ≤ scalarLoss S a r b ∧
    (scalarLoss S a r b = vVal S * (relu (1-a))^2 ↔
      a ≤ 1 ∧ r = 0 ∧ b = (1-a)*muVal S) := by
  obtain ⟨_, hf, he, _⟩ := scalarFloor_bounds h0 h1 ha
  obtain ⟨hl, hx⟩ := scalar_minimum h0 h1 ha r b
  refine ⟨hf.trans hl, ?_⟩
  constructor
  · intro h
    have heq : scalarFloor S a = vVal S * (relu (1-a))^2 := le_antisymm (hl.trans h.le) hf
    have ht := he.mp heq
    have hy := hx.mp (h.trans heq.symm)
    rw [bestShift, if_pos ht] at hy
    exact ⟨ht, hy⟩
  · rintro ⟨ht, hr, hb⟩
    rw [← he.mpr ht, hx, bestShift, if_pos ht]
    exact ⟨hr, hb⟩

theorem scalar_uncoupled (h0 : 0 < S) (h1 : S < 1) (a b : ℝ) :
    scalarLoss S a 0 b = conditionalLoss S a b := by
  letI := inputLaw_probability h0 h1
  rw [scalar_condition h0 h1]
  simp

theorem scalar_zero_iff (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (r b : ℝ) :
    scalarLoss S a r b = 0 ↔ a = 1 ∧ r = 0 ∧ b = 0 := by
  obtain ⟨_, hf, _, hz⟩ := scalarFloor_bounds h0 h1 ha
  obtain ⟨hl, he⟩ := scalar_minimum h0 h1 ha r b
  have hn := (mul_nonneg (vVal_bounds h0 h1).1.le (sq_nonneg _)).trans hf
  constructor
  · intro h
    have ht := le_antisymm (hl.trans h.le) hn
    have ha' := hz.mp ht
    have hx := he.mp (h.trans ht.symm)
    simp [bestShift, ha'] at hx
    exact ⟨ha', hx⟩
  · rintro ⟨ha', hr, hb⟩
    rw [← hz.mpr ha', he]
    exact ⟨hr, by simp [bestShift, ha', hb]⟩

#print axioms bestShift
#print axioms scalarFloor
#print axioms residual
#print axioms middleLoss
#print axioms affine_square_integral
#print axioms conditional_integral
#print axioms conditional_dead
#print axioms conditional_live
#print axioms conditional_middle
#print axioms residual_integral
#print axioms residual_dead
#print axioms residual_affine
#print axioms residual_live
#print axioms residual_middle
#print axioms conditional_deriv
#print axioms residual_continuous
#print axioms conditional_C1
#print axioms shift_range
#print axioms bestShift_active
#print axioms residual_neg
#print axioms residual_pos
#print axioms residual_best
#print axioms residual_zero_iff
#print axioms conditional_best
#print axioms conditional_zero
#print axioms conditional_strict
#print axioms conditional_minimum
#print axioms scalarFloor_bounds
#print axioms affine_ae_constant
#print axioms conditional_continuous
#print axioms scalar_minimum
#print axioms scalar_strict
#print axioms scalar_lower
#print axioms scalar_uncoupled
#print axioms scalar_zero_iff

end
end MaisO51
