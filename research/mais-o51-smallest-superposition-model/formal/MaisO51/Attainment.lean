import MaisO51.Scalar

/-! Optimal axes, a uniform box for the axis sublevel and global attainment. -/
namespace MaisO51
open MeasureTheory Set Filter
noncomputable section

variable {S a r b : ℝ} {p : Parameters}

theorem scalar_nonneg (S a r b : ℝ) : 0 ≤ scalarLoss S a r b :=
  integral_nonneg fun _ => sq_nonneg _

theorem dropped_error (h0 : 0 < S) (h1 : S < 1) (b : ℝ) :
    vVal S ≤ scalarLoss S 0 0 b ∧ (scalarLoss S 0 0 b = vVal S ↔ b = muVal S) := by
  simpa [scalarFloor, bestShift] using scalar_minimum h0 h1 (le_refl (0 : ℝ)) 0 b

theorem axis_benchmarks (hp : Admissible p) :
    axisValue p.S p.I ≤ vVal p.S ∧ axisValue p.S p.I ≤ p.I * vVal p.S := by
  have hv := (vVal_bounds hp.1.1 hp.1.2.1).1.le
  unfold axisValue
  exact ⟨by simpa using mul_le_mul_of_nonneg_right (min_le_left 1 p.I) hv,
    mul_le_mul_of_nonneg_right (min_le_right 1 p.I) hv⟩

theorem axis_lower (hp : Admissible p) (z : Config) (hz : Axis z) :
    axisValue p.S p.I ≤ loss p z := by
  have hi := hp.1.2.2
  rw [loss_scalar p hp.1.1 hp.1.2.1]
  rcases mul_eq_zero.mp hz with h | h
  · simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero]
    exact (axis_benchmarks hp).1.trans (le_add_of_le_of_nonneg
      (dropped_error hp.1.1 hp.1.2.1 _).1 (mul_nonneg hi.le (scalar_nonneg ..)))
  · simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    exact (axis_benchmarks hp).2.trans (le_add_of_nonneg_of_le (scalar_nonneg ..)
      (mul_le_mul_of_nonneg_left (dropped_error hp.1.1 hp.1.2.1 _).1 hi.le))

theorem axis_family_exists (S I : ℝ) : ∃ z, axisFamily S I z := by
  rcases le_total I 1 with h | h
  · exact ⟨⟨1,0,0,muVal S⟩, Or.inl ⟨h, Or.inl rfl⟩⟩
  · exact ⟨⟨0,1,muVal S,0⟩, Or.inr ⟨h, Or.inl rfl⟩⟩

theorem axis_family_value (hp : Admissible p) (z : Config) (hz : axisFamily p.S p.I z) :
    Axis z ∧ loss p z = axisValue p.S p.I := by
  have hd := (dropped_error hp.1.1 hp.1.2.1 (muVal p.S)).2.mpr rfl
  have he := (scalar_zero_iff hp.1.1 hp.1.2.1 zero_le_one 0 0).mpr ⟨rfl, rfl, rfl⟩
  rw [loss_scalar p hp.1.1 hp.1.2.1]
  rcases hz with ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩
  all_goals simp [Axis, flipWeights, axisValue, h, hd, he, min_eq_left, min_eq_right]

theorem axis_family_exact (hp : Admissible p) (z : Config) :
    axisFamily p.S p.I z ↔ Axis z ∧ loss p z = axisValue p.S p.I := by
  refine ⟨axis_family_value hp z, ?_⟩
  rintro ⟨hz, he⟩
  have hi := hp.1.2.2
  have hv := (vVal_bounds hp.1.1 hp.1.2.1).1
  obtain ⟨hv1, hv2⟩ := axis_benchmarks hp
  rw [loss_scalar p hp.1.1 hp.1.2.1] at he
  rcases mul_eq_zero.mp hz with h | h
  · simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero] at he
    obtain ⟨hd, hde⟩ := dropped_error hp.1.1 hp.1.2.1 z.b₁
    have hu := mul_nonneg hi.le (scalar_nonneg p.S (z.w₂^2) 0 z.b₂)
    have hb := hde.mp (by linarith)
    have hx := (mul_eq_zero.mp (show p.I * scalarLoss p.S (z.w₂^2) 0 z.b₂ = 0 by
      linarith)).resolve_left hi.ne'
    obtain ⟨hw, _, hc⟩ := (scalar_zero_iff hp.1.1 hp.1.2.1 (sq_nonneg z.w₂) 0 z.b₂).mp hx
    refine Or.inr ⟨le_of_mul_le_mul_right (by linarith) hv, ?_⟩
    rcases sq_eq_one_iff.mp hw with hw | hw
    · left
      exact show z = ⟨0,1,muVal p.S,0⟩ from
        (show z = ⟨z.w₁,z.w₂,z.b₁,z.b₂⟩ from rfl).trans (by rw [h, hw, hb, hc])
    · right
      exact (show z = ⟨z.w₁,z.w₂,z.b₁,z.b₂⟩ from rfl).trans (by simp [h, hw, hb, hc, flipWeights])
  · simp only [h, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at he
    obtain ⟨hd, hde⟩ := dropped_error hp.1.1 hp.1.2.1 z.b₂
    have hu := scalar_nonneg p.S (z.w₁^2) 0 z.b₁
    have hl := mul_le_mul_of_nonneg_left hd hi.le
    have hb := hde.mp (le_antisymm (le_of_mul_le_mul_left (by linarith) hi) hd)
    have hx : scalarLoss p.S (z.w₁^2) 0 z.b₁ = 0 := by linarith
    obtain ⟨hw, _, hc⟩ := (scalar_zero_iff hp.1.1 hp.1.2.1 (sq_nonneg z.w₁) 0 z.b₁).mp hx
    refine Or.inl ⟨le_of_mul_le_mul_right (by linarith) hv, ?_⟩
    rcases sq_eq_one_iff.mp hw with hw | hw
    · left
      exact (show z = ⟨z.w₁,z.w₂,z.b₁,z.b₂⟩ from rfl).trans (by rw [h, hw, hb, hc])
    · right
      exact (show z = ⟨z.w₁,z.w₂,z.b₁,z.b₂⟩ from rfl).trans (by simp [h, hw, hb, hc, flipWeights])

theorem zero_weights_loss (hp : Admissible p) (u v : ℝ) :
    loss p ⟨0,0,u,v⟩ = (1+p.I)*vVal p.S +
      (relu u - muVal p.S)^2 + p.I * (relu v - muVal p.S)^2 := by
  rw [loss_scalar p hp.1.1 hp.1.2.1]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero,
    scalar_uncoupled hp.1.1 hp.1.2.1, conditional_zero hp.1.1 hp.1.2.1]
  ring

theorem zero_weights_strict (hp : Admissible p) (u v : ℝ) :
    axisValue p.S p.I < loss p ⟨0,0,u,v⟩ := by
  rw [zero_weights_loss hp]
  have hi := hp.1.2.2
  have hv := (vVal_bounds hp.1.1 hp.1.2.1).1
  linarith [(axis_benchmarks hp).1, mul_pos hi hv, sq_nonneg (relu u - muVal p.S),
    mul_nonneg hi.le (sq_nonneg (relu v - muVal p.S))]

def signalRatio (S : ℝ) : ℝ := Real.sqrt (3 * vVal S / qVal S)

def signalCap (S : ℝ) : ℝ := (1 + signalRatio S) / (1 - signalRatio S)

theorem signal_ratio_lt (h0 : 0 < S) (h1 : S < 1) : signalRatio S < 1 := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  rw [signalRatio, Real.sqrt_lt' one_pos, div_lt_iff₀ hq]
  linarith [(vVal_bounds h0 h1).2]

theorem signal_cap_ge (h0 : 0 < S) (h1 : S < 1) : 1 ≤ signalCap S := by
  rw [signalCap, le_div_iff₀ (sub_pos.mpr (signal_ratio_lt h0 h1))]
  have hr : 0 ≤ signalRatio S := Real.sqrt_nonneg _
  linarith

theorem signal_bound (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a)
    (hf : scalarLoss S a r b ≤ vVal S) : a ≤ signalCap S := by
  rcases le_or_gt a 1 with h | h
  · exact h.trans (signal_cap_ge h0 h1)
  have hq : 0 < qVal S := sub_pos.mpr h1
  have ht := (scalar_minimum h0 h1 ha r b).1.trans hf
  rw [scalarFloor, if_neg (not_le.mpr h), div_le_iff₀ (by positivity)] at ht
  have hx : (a-1)/(a+1) ≤ signalRatio S := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (by positivity) hq]
    linarith
  rw [div_le_iff₀ (by positivity)] at hx
  rw [signalCap, le_div_iff₀ (sub_pos.mpr (signal_ratio_lt h0 h1))]
  linarith

theorem sublevel_errors (hp : Admissible p) (z : Config) (hz : loss p z ≤ axisValue p.S p.I) :
    scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ ≤ vVal p.S ∧
    scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ ≤ vVal p.S := by
  obtain ⟨hA, hB⟩ := axis_benchmarks hp
  have hi := hp.1.2.2
  have hl := hp.2
  have hn : 0 ≤ 2*p.lam*z.w₁^2*z.w₂^2 := by positivity
  rw [loss_scalar p hp.1.1 hp.1.2.1] at hz
  constructor
  · linarith [mul_nonneg hi.le (scalar_nonneg p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂)]
  · apply le_of_mul_le_mul_left _ hi
    linarith [scalar_nonneg p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁]

theorem sublevel_signals (hp : Admissible p) (z : Config) (hz : loss p z ≤ axisValue p.S p.I) :
    z.w₁^2 ≤ signalCap p.S ∧ z.w₂^2 ≤ signalCap p.S ∧ |z.w₁ * z.w₂| ≤ signalCap p.S := by
  obtain ⟨hf, hg⟩ := sublevel_errors hp z hz
  have ha := signal_bound hp.1.1 hp.1.2.1 (sq_nonneg z.w₁) hf
  have hc := signal_bound hp.1.1 hp.1.2.1 (sq_nonneg z.w₂) hg
  exact ⟨ha, hc, abs_le.mpr ⟨by nlinarith [sq_nonneg (z.w₁ + z.w₂)],
    by nlinarith [sq_nonneg (z.w₁ - z.w₂)]⟩⟩

theorem joint_restrict_square (h0 : 0 < S) (h1 : S < 1) :
    (jointLaw S).restrict (Icc 0 1 ×ˢ Icc 0 1) = jointLaw S := by
  letI := inputLaw_probability h0 h1
  unfold jointLaw
  rw [← Measure.prod_restrict, inputLaw_restrict]

theorem scalar_dead (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a)
    (hb : b ≤ -(a + |r|)) : scalarLoss S a r b = qVal S / 3 := by
  rw [← conditional_dead h0 h1 (le_refl (0 : ℝ)) (le_refl (-(0 : ℝ))),
    ← scalar_uncoupled h0 h1]
  unfold scalarLoss
  rw [← joint_restrict_square h0 h1]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro xy hxy
  have hx := mul_le_of_le_one_right ha hxy.1.2
  have hy : r * xy.2 ≤ |r| := (mul_le_mul_of_nonneg_right (le_abs_self r) hxy.2.1).trans
    (mul_le_of_le_one_right (abs_nonneg r) hxy.2.2)
  have he : a * xy.1 + r * xy.2 + b ≤ 0 := by linarith
  simp [relu, max_eq_right he]

theorem scalar_atom_bound (h0 : 0 < S) (h1 : S < 1) (a r b : ℝ) :
    S^2 * (relu b)^2 ≤ scalarLoss S a r b := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  unfold scalarLoss
  rw [joint_decomposition h0 h1 (by unfold relu; fun_prop)]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_pos h0 hq).le
    (integral_nonneg (fun _ => sq_nonneg _)))
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_pos h0 hq).le
    (integral_nonneg (fun _ => sq_nonneg _)))
  simp

theorem bias_bounds (h0 : 0 < S) (h1 : S < 1) (ha : 0 ≤ a) (hr : |r| ≤ signalCap S)
    (hf : scalarLoss S a r b ≤ vVal S) :
    -2 * signalCap S < b ∧ b ≤ Real.sqrt (vVal S) / S := by
  constructor
  · by_contra! h
    have hb : b ≤ -(a + |r|) := by linarith [signal_bound h0 h1 ha hf]
    rw [scalar_dead h0 h1 ha hb] at hf
    exact (not_le_of_gt (vVal_bounds h0 h1).2) hf
  · have he := (scalar_atom_bound h0 h1 a r b).trans hf
    rw [← mul_pow] at he
    rw [le_div_iff₀ h0, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left b 0) h0.le).trans (Real.le_sqrt_of_sq_le he)

abbrev Physical := ℝ × ℝ × ℝ × ℝ

def unpack (x : Physical) : Config := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

def physicalLoss (p : Parameters) (x : Physical) : ℝ := loss p (unpack x)

theorem loss_continuous (hp : Admissible p) : Continuous (physicalLoss p) := by
  letI := jointLaw_probability hp.1.1 hp.1.2.1
  let f : Physical → ℝ × ℝ → ℝ := fun x => reconstruction p.I (unpack x)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun u : Physical × (ℝ × ℝ) => reconstruction p.I (unpack u.1) u.2)
    unfold reconstruction firstError secondError relu unpack
    fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ := jointLaw p.S)
    hf (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  rw [joint_restrict_square hp.1.1 hp.1.2.1] at hc
  have hpen : Continuous (fun x => penalty p.lam (unpack x)) := by
    unfold penalty unpack
    fun_prop
  exact hc.add hpen

def axisSublevel (p : Parameters) : Set Physical :=
  coords '' {z | loss p z ≤ axisValue p.S p.I}

theorem mem_axisSublevel (p : Parameters) (x : Physical) :
    x ∈ axisSublevel p ↔ physicalLoss p x ≤ axisValue p.S p.I := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨unpack x, h, rfl⟩

theorem sublevel_nonempty (hp : Admissible p) : (axisSublevel p).Nonempty := by
  obtain ⟨z, hz⟩ := axis_family_exists p.S p.I
  exact ⟨coords z, z, (axis_family_value hp z hz).2.le, rfl⟩

def axisBox (S : ℝ) : Set Physical :=
  let U := signalCap S
  let W := Icc (-Real.sqrt U) (Real.sqrt U)
  let B := Icc (-2 * U) (Real.sqrt (vVal S) / S)
  W ×ˢ W ×ˢ B ×ˢ B

theorem sublevel_box (hp : Admissible p) : axisSublevel p ⊆ axisBox p.S := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ha, hc, hr⟩ := sublevel_signals hp z hz
  obtain ⟨hf, hg⟩ := sublevel_errors hp z hz
  have hb := bias_bounds hp.1.1 hp.1.2.1 (sq_nonneg _) hr hf
  have hd := bias_bounds hp.1.1 hp.1.2.1 (sq_nonneg _) hr hg
  have bound (w : ℝ) (h : w^2 ≤ signalCap p.S) :
      w ∈ Icc (-Real.sqrt (signalCap p.S)) (Real.sqrt (signalCap p.S)) :=
    abs_le.mp (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
  exact ⟨bound _ ha, bound _ hc, ⟨hb.1.le, hb.2⟩, ⟨hd.1.le, hd.2⟩⟩

theorem sublevel_compact (hp : Admissible p) : IsCompact (axisSublevel p) := by
  have hbox : IsCompact (axisBox p.S) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hbox.of_isClosed_subset _ (sublevel_box hp)
  rw [show axisSublevel p = {x | physicalLoss p x ≤ axisValue p.S p.I} from
    Set.ext (mem_axisSublevel p)]
  exact isClosed_le (loss_continuous hp) continuous_const

theorem winner_exists (hp : Admissible p) : ∃ z, Winner p z := by
  obtain ⟨x, hx, hmin⟩ := (sublevel_compact hp).exists_isMinOn (sublevel_nonempty hp)
    (loss_continuous hp).continuousOn
  refine ⟨unpack x, fun z => ?_⟩
  by_cases hz : loss p z ≤ axisValue p.S p.I
  · have hcmp : ∀ y ∈ axisSublevel p, physicalLoss p x ≤ physicalLoss p y :=
      fun _ hy => hmin hy
    exact hcmp (coords z) ⟨z, hz, rfl⟩
  · exact ((mem_axisSublevel p x).mp hx).trans (le_of_not_ge hz)

theorem attainment_target : AttainmentTarget :=
  fun p hp => ⟨winner_exists hp, sublevel_compact hp, axis_family_exists p.S p.I,
    axis_lower hp, axis_family_exact hp⟩

theorem escape_loss (hp : Admissible p) (k : ℝ) (hk : 0 ≤ k) :
    physicalLoss p (0,0,-k,-k) = (1 + p.I) * (qVal p.S / 3) := by
  change loss p ⟨0,0,-k,-k⟩ = _
  rw [zero_weights_loss hp]
  simp only [relu, max_eq_right (neg_nonpos.mpr hk), vVal]
  ring

theorem loss_not_coercive (hp : Admissible p) :
    ¬ Tendsto (physicalLoss p) (cocompact Physical) atTop := by
  let path : ℝ → Physical := fun k => (0,0,-k,-k)
  have ht : Tendsto path atTop (cocompact Physical) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop_mono _ (tendsto_id (α := ℝ))
    intro k
    simp only [path, Prod.norm_def, norm_neg, Real.norm_eq_abs, id_eq]
    exact (le_abs_self k).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  intro h
  obtain ⟨k, hk, hlarge⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((h.comp ht).eventually (eventually_gt_atTop ((1+p.I)*(qVal p.S/3))))).exists
  exact (lt_irrefl _) (hlarge.trans_eq (escape_loss hp k hk))

theorem winner_sublevel (hp : Admissible p) {z : Config} (hz : Winner p z) :
    loss p z ≤ axisValue p.S p.I := by
  obtain ⟨y, hy⟩ := axis_family_exists p.S p.I
  exact (hz y).trans (axis_family_value hp y hy).2.le

theorem minimum_value_unique (hp : Admissible p) : ∃! m, MinimumAt p m := by
  obtain ⟨z, hz⟩ := winner_exists hp
  refine ⟨loss p z, ⟨z, hz, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact le_antisymm (hy z) (hz y)

#print axioms scalar_nonneg
#print axioms dropped_error
#print axioms axis_benchmarks
#print axioms axis_lower
#print axioms axis_family_exists
#print axioms axis_family_value
#print axioms axis_family_exact
#print axioms zero_weights_loss
#print axioms zero_weights_strict
#print axioms signalRatio
#print axioms signalCap
#print axioms signal_ratio_lt
#print axioms signal_cap_ge
#print axioms signal_bound
#print axioms sublevel_errors
#print axioms sublevel_signals
#print axioms joint_restrict_square
#print axioms scalar_dead
#print axioms scalar_atom_bound
#print axioms bias_bounds
#print axioms Physical
#print axioms unpack
#print axioms physicalLoss
#print axioms loss_continuous
#print axioms axisSublevel
#print axioms mem_axisSublevel
#print axioms sublevel_nonempty
#print axioms axisBox
#print axioms sublevel_box
#print axioms sublevel_compact
#print axioms winner_exists
#print axioms attainment_target
#print axioms escape_loss
#print axioms loss_not_coercive
#print axioms winner_sublevel
#print axioms minimum_value_unique

end
end MaisO51
