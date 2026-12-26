import MaisO51.Selection
namespace MaisO51
noncomputable section
open Set MeasureTheory Filter Topology
variable {S I l c : ℝ}


theorem axis_swap (hi : 0 < I) (S : ℝ) :
    axisValue S I = I * axisValue S (1/I) := by
  unfold axisValue
  rw [← mul_assoc, mul_min_of_nonneg _ _ hi.le, mul_one, mul_one_div_cancel hi.ne',min_comm]

theorem improve_swap (h : RayDomain S I) (hl : 0 < l) :
    Improves S I l ↔ Improves S (1/I) (l/I) := by
  have e (z : Config) : loss ⟨S,I,l⟩ z < axisValue S I ↔
      loss ⟨S,1/I,l/I⟩ (exchangeFeatures z) < axisValue S (1/I) := by
    rw [loss_exchange _ h,axis_swap h.2.2, mul_lt_mul_iff_of_pos_left h.2.2]
    rfl
  constructor
  · rintro ⟨_,z,hz⟩
    exact ⟨div_pos hl h.2.2,_,(e z).mp hz⟩
  · rintro ⟨_,z,hz⟩
    exact ⟨hl,exchangeFeatures z,(e _).mpr (by rwa [exchange_twice])⟩

theorem cut_swap (h : RayDomain S I) (hc : Cut S I c) : Cut S (1/I) (c/I) := by
  refine ⟨div_nonneg hc.1 h.2.2.le,fun l hl => ?_⟩
  have u := mul_pos hl h.2.2
  have e := improve_swap h u
  rw [mul_div_cancel_right₀ _ h.2.2.ne'] at e
  rw [← e,hc.2 _ u,lt_div_iff₀ h.2.2]

theorem strict_axis_normal (h : RayDomain S I) (hi : I ≤ 1)
    {z : Config} (hz : ¬ Axis z) :
    axisValue S I < loss ⟨S,I,axisValue S I⟩ z := by
  let a := min (z.w₁^2) 1
  let b := min (z.w₂^2) 1
  have ha : relu (1-z.w₁^2) = 1-a := by unfold relu a; simp only [min_def,max_def]; split_ifs <;> linarith
  have hb : relu (1-z.w₂^2) = 1-b := by unfold relu b; simp only [min_def,max_def]; split_ifs <;> linarith
  have u := (scalarFloor_bounds h.1 h.2.1 (sq_nonneg z.w₁)).2.1.trans_lt
    (scalar_strict h.1 h.2.1 (sq_nonneg z.w₁) (r := z.w₁*z.w₂) hz z.b₁)
  have v := (scalar_lower h.1 h.2.1 (sq_nonneg z.w₂) (z.w₁*z.w₂) z.b₂).1
  rw [ha] at u
  rw [hb] at v
  have hv := (vVal_bounds h.1 h.2.1).1
  have hab : a*b ≤ z.w₁^2*z.w₂^2 :=
    mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (sq_nonneg _) zero_le_one) (sq_nonneg _)
  rw [loss_scalar _ h.1 h.2.1]
  simp only [axisValue,min_eq_right hi]
  have hh := h.2.2
  nlinarith only [u,mul_le_mul_of_nonneg_left v hh.le,
    mul_le_mul_of_nonneg_left hab (show 0 ≤ 2*I*vVal S by positivity),
    mul_nonneg hv.le (add_nonneg (sq_nonneg (1-a-I*b))
      (mul_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hi)) (sq_nonneg b)))]

theorem strict_axis (h : RayDomain S I) {z : Config} (hz : ¬ Axis z) :
    axisValue S I < loss ⟨S,I,axisValue S I⟩ z := by
  rcases le_total I 1 with hi|hi
  · exact strict_axis_normal h hi hz
  have hh : RayDomain S (1/I) := ⟨h.1,h.2.1,one_div_pos.mpr h.2.2⟩
  have hn : ¬ Axis (exchangeFeatures z) := by simpa [Axis,exchangeFeatures,mul_comm] using hz
  have u := strict_axis_normal hh ((div_le_iff₀ h.2.2).mpr (by simpa)) hn
  rw [loss_exchange _ h]
  simp only [dual,axis_swap h.2.2,mul_div_cancel_left₀ _ h.2.2.ne']
  exact (mul_lt_mul_iff_of_pos_left h.2.2).mpr u

def gain (S I : ℝ) (z : Config) :=
  (axisValue S I - loss ⟨S,I,0⟩ z) / (2*(z.w₁*z.w₂)^2)

theorem gain_lt {z : Config} (hz : ¬ Axis z) :
    loss ⟨S,I,l⟩ z < axisValue S I ↔ l < gain S I z := by
  rw [loss_penalty,gain,lt_div_iff₀ (mul_pos two_pos (sq_pos_of_ne_zero hz))]
  dsimp
  constructor <;> intro u <;> linarith

theorem gain_bound (h : RayDomain S I) {z : Config} (hz : ¬ Axis z) :
    gain S I z < axisValue S I := by
  have e := strict_axis h hz
  rw [loss_penalty] at e
  rw [gain,div_lt_iff₀ (mul_pos two_pos (sq_pos_of_ne_zero hz))]
  dsimp at e
  linarith

theorem gains_nonempty (S I : ℝ) : (quotientSet S I).Nonempty :=
  ⟨_,⟨1,1,0,0⟩,by simp [Axis],rfl⟩

theorem gains_bdd (h : RayDomain S I) : BddAbove (quotientSet S I) := by
  refine ⟨axisValue S I,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (gain_bound h hz).le

theorem improves_gain (h : RayDomain S I) (hl : 0 < l) :
    Improves S I l ↔ ∃ z, ¬ Axis z ∧ l < gain S I z := by
  constructor
  · rintro ⟨_,z,hu⟩
    have hz : ¬ Axis z := fun ha => not_le.mpr hu (axis_lower (p := ⟨S,I,l⟩) ⟨h,hl⟩ z ha)
    exact ⟨z,hz,(gain_lt hz).mp hu⟩
  · rintro ⟨z,hz,hu⟩
    exact ⟨hl,z,(gain_lt hz).mpr hu⟩

theorem cut_sup (h : RayDomain S I) : Cut S I (max 0 (sSup (quotientSet S I))) := by
  refine ⟨le_max_left _ _,fun l hl => ?_⟩
  rw [improves_gain h hl,lt_max_iff,or_iff_right (not_lt.mpr hl.le),lt_csSup_iff (gains_bdd h) (gains_nonempty S I)]
  constructor
  · rintro ⟨z,hz,hu⟩
    exact ⟨_,⟨z,hz,rfl⟩,hu⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,hu⟩
    exact ⟨z,hz,hu⟩

theorem cut_eq_of_spec {S I c d : ℝ} (hc : Cut S I c) (hd : Cut S I d) : c = d := by
  have bound : ∀ a b, Cut S I a → Cut S I b → a ≤ b := by
    intro a b ha hb
    by_contra! h
    have h₀ := hb.1
    have h₁ : 0 < (a+b)/2 := by linarith
    have h₂ := (hb.2 _ h₁).mp ((ha.2 _ h₁).mpr (by linarith))
    linarith
  exact le_antisymm (bound c d hc hd) (bound d c hd hc)


theorem cut_minimum (h : RayDomain S I) (hc : Cut S I c) (hl : 0 < l) (he : c ≤ l) :
    MinimumAt ⟨S,I,l⟩ (axisValue S I) := by
  obtain ⟨z,hz⟩ := axis_family_exists S I
  have e := (axis_family_value (p := ⟨S,I,l⟩) ⟨h,hl⟩ z hz).2
  refine ⟨z,fun y => e.le.trans (le_of_not_gt ?_),e⟩
  exact fun u => not_lt.mpr he ((hc.2 l hl).mp ⟨hl,y,u⟩)

theorem cut_super (h : RayDomain S I) (hc : Cut S I c) (hl : 0 < l) :
    Superposition ⟨S,I,l⟩ ↔ l < c := by
  constructor
  · intro hs
    by_contra! he
    obtain ⟨a,ha⟩ := axis_family_exists S I
    obtain ⟨hu,hv⟩ := axis_family_value (p := ⟨S,I,l⟩) ⟨h,hl⟩ a ha
    exact hs ⟨a,(winner_at_value (cut_minimum h hc hl he)).mpr hv,hu⟩
  · rintro he ⟨z,hw,hz⟩
    obtain ⟨_,y,hy⟩ := (hc.2 _ hl).mpr he
    exact not_le.mpr hy ((axis_lower (p := ⟨S,I,l⟩) ⟨h,hl⟩ z hz).trans (hw y))

theorem cut_tie (h : RayDomain S I) (hc : Cut S I c) (hl : 0 < l) (he : c ≤ l)
    {z : Config} (hz : ¬ Axis z) : Winner ⟨S,I,l⟩ z ↔ gain S I z = l := by
  rw [winner_at_value (cut_minimum h hc hl he),loss_penalty,gain,
    div_eq_iff (mul_pos two_pos (sq_pos_of_ne_zero hz)).ne']
  dsimp
  constructor <;> intro u <;> linarith

theorem cut_above (h : RayDomain S I) (hc : Cut S I c) (hl : 0 < l) (he : c < l)
    (z : Config) : Winner ⟨S,I,l⟩ z ↔ axisFamily S I z := by
  change _ ↔ axisFamily (⟨S,I,l⟩ : Parameters).S (⟨S,I,l⟩ : Parameters).I z
  rw [axis_family_exact (p := ⟨S,I,l⟩) ⟨h,hl⟩ z]
  constructor
  · intro hw
    refine ⟨?_,(winner_at_value (cut_minimum h hc hl he.le)).mp hw⟩
    by_contra hz
    have e := (cut_tie h hc hl he.le hz).mp hw
    have hu : 0 < (l+c)/2 := by linarith [hc.1]
    have v := (hc.2 _ hu).mp ((improves_gain h hu).mpr ⟨z,hz,by linarith⟩)
    linarith
  · exact fun u => (winner_at_value (cut_minimum h hc hl he.le)).mpr u.2

theorem cross_mono {z y : Config} (hz : Winner ⟨S,I,c⟩ z) (hl : l < c)
    (hy : Winner ⟨S,I,l⟩ y) : |z.w₁*z.w₂| ≤ |y.w₁*y.w₂| := by
  have u := hz y
  have v := hy z
  rw [loss_penalty,loss_penalty ⟨S,I,c⟩ y] at u
  rw [loss_penalty,loss_penalty ⟨S,I,l⟩ z] at v
  dsimp at u v
  rw [← sq_le_sq]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  linarith

#print axioms axis_swap
#print axioms improve_swap
#print axioms cut_swap
#print axioms strict_axis_normal
#print axioms strict_axis
#print axioms gain
#print axioms gain_lt
#print axioms gain_bound
#print axioms gains_nonempty
#print axioms gains_bdd
#print axioms improves_gain
#print axioms cut_sup
#print axioms cut_eq_of_spec
#print axioms cut_minimum
#print axioms cut_super
#print axioms cut_tie
#print axioms cut_above
#print axioms cross_mono

end
end MaisO51
