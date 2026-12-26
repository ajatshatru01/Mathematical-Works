import MaisO51.SignExclusion
import MaisO51.LiveBias
import MaisO51.CutNear
import MaisO51.Slices

namespace MaisO51
noncomputable section
open Set Filter Topology
variable {S I l c d : ℝ}

def axisTest (S I d l : ℝ) (z : Config) : Prop :=
  |z.w₁*z.w₂| < z.w₁^2*d+z.b₁ ∧ |z.w₁*z.w₂| < z.b₂ ∧
  2*I*vVal S < (2*l+(I+qVal S*(1-d))*vVal S)*z.w₁^2

theorem axisTest_exclusion (h : RayDomain S I) (hl : 0 < l) (hd : 0 ≤ d) (hu : d ≤ 1)
    {z : Config} (hw : Winner ⟨S,I,l⟩ z) (hz : ¬ Axis z) : ¬ axisTest S I d l z := by
  rintro ⟨ha,hb,he⟩
  have hp : Admissible ⟨S,I,l⟩ := ⟨h,hl⟩
  have ht := winner_sign hp hw hz
  have hv := (vVal_bounds h.1 h.2.1).1
  have hi := h.2.2
  have hc : 0 < z.w₂^2 := sq_pos_of_ne_zero (right_ne_zero_of_mul (show z.w₁*z.w₂ ≠ 0 from hz))
  have hA := strong_slice h.1 h.2.1 (sq_nonneg z.w₁) hd hu ha.le
  have hB := (winner_bias_min hp hw).2
  change BiasMin S _ _ _ at hB
  let t := -(z.w₁*z.w₂)
  have ht' : 0 < t := neg_pos.mpr ht
  have hb' : t ≤ z.b₂ := (neg_le_abs _).trans hb.le
  have hbm : BiasMin S (z.w₂^2) (-t) z.b₂ := by simpa [t] using hB
  have e := affine_floor h.1 h.2.1 hc ht' hb' (optimal_balance h.1 h.2.1 hc ht' hbm)
  simp only [t,neg_neg,neg_sq] at e
  have u : loss ⟨S,I,l⟩ z ≤ I*vVal S :=
    (winner_sublevel hp hw).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)
  rw [loss_scalar _ h.1 h.2.1] at u
  dsimp only at u
  rw [e,mul_pow] at u
  rw [mul_pow] at hA
  linarith only [u,hA,mul_lt_mul_of_pos_right he hc,
    mul_nonneg (mul_nonneg hi.le hv.le) (sq_nonneg (z.w₂^2))]

theorem axisTest_near (hd : 0 < d) (h1 : S < 1)
    (he : 2*I*vVal S < 2*c+(I+qVal S*(1-d))*vVal S)
    {a : Config} (ha : a.w₁^2 = 1) (hb : a.w₂ = 0) (hu : a.b₁ = 0) (hv : a.b₂ = muVal S)
    (f : ℝ × Physical → Physical) (hf : Continuous f) (x : ℝ × Physical)
    (hx : x.1 = c) (hy : f x = coords a) :
    ∀ᶠ y in 𝓝 x, axisTest S I d y.1 (unpack (f y)) := by
  have hm : 0 < muVal S := by unfold muVal qVal; linarith
  have hh : axisTest S I d x.1 (unpack (f x)) := by
    simpa [hy,hx,axisTest,coords,unpack,ha,hb,hu,hv] using And.intro hd (And.intro hm he)
  have ho : IsOpen {y : ℝ × Physical | axisTest S I d y.1 (unpack (f y))} := by
    simp only [axisTest,unpack,Set.setOf_and]
    apply IsOpen.inter
    · apply isOpen_lt <;> fun_prop
    · apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  exact ho.mem_nhds hh

theorem exchange_one (h0 : 0 < S) (h1 : S < 1) {z : Config}
    (hw : Winner ⟨S,1,l⟩ z) : Winner ⟨S,1,l⟩ (exchangeFeatures z) := by
  have e (x : Config) : loss ⟨S,1,l⟩ x = loss ⟨S,1,l⟩ (exchangeFeatures x) := by
    simpa [dual] using loss_exchange ⟨S,1,l⟩ ⟨h0,h1,one_pos⟩ x
  intro y
  rw [← e z,e y]
  exact hw _

theorem limiting_axis (h : RayDomain S I) (hc : Cut S I c) (hp : 0 < c)
    (hn : ¬ Coexistence ⟨S,I,c⟩) (hi : I ≤ 1) : c ≤ (I-qVal S)*vVal S/2 := by
  by_contra! ht
  have ho : ∀ᶠ d : ℝ in 𝓝[>] 0, 2*I*vVal S < 2*c+(I+qVal S*(1-d))*vVal S := by
    have hf : Continuous (fun d : ℝ => 2*c+(I+qVal S*(1-d))*vVal S) := by fun_prop
    have he : 2*I*vVal S < 2*c+(I+qVal S*(1-0))*vVal S := by linarith
    exact ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds he)
  have hl : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hu' : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨d,he,hd,hu⟩ := (ho.and (hl.and hu')).exists
  let P (l : ℝ) (z : Config) := axisTest S I d l z ∨
    (I = 1 ∧ axisTest S I d l (exchangeFeatures z))
  have hh (a : Config) (ha : axisFamily S I a) :
      ∀ᶠ x : ℝ × Physical in 𝓝 (c,coords a), P x.1 (unpack x.2) := by
    rcases ha with ⟨_,ha⟩|⟨hi',ha⟩
    · apply (axisTest_near hd h.2.1 he (a := a) _ _ _ _ Prod.snd continuous_snd
        (c,coords a) rfl rfl).mono
      · exact fun _ u => Or.inl u
      all_goals rcases ha with rfl|rfl <;> norm_num [flipWeights]
    · let f (x : ℝ × Physical) := coords (exchangeFeatures (unpack x.2))
      have hf : Continuous f := by unfold f coords exchangeFeatures unpack; fun_prop
      apply (axisTest_near hd h.2.1 he (a := exchangeFeatures a) _ _ _ _ f hf
        (c,coords a) rfl rfl).mono
      · exact fun _ u => Or.inr ⟨le_antisymm hi hi',u⟩
      all_goals rcases ha with rfl|rfl <;> norm_num [flipWeights,exchangeFeatures]
  obtain ⟨δ,hδ,hall⟩ := cut_near h hc hp hn P hh
  obtain ⟨l,hl,hl'⟩ := exists_between (max_lt hp (sub_lt_self c hδ))
  obtain ⟨hl0,hl1⟩ := max_lt_iff.mp hl
  obtain ⟨z,hw⟩ := winner_exists (p := ⟨S,I,l⟩) ⟨h,hl0⟩
  have hz : ¬ Axis z := fun u => (cut_super h hc hl0).mpr hl' ⟨z,hw,u⟩
  rcases hall l hl0 hl1 hl' z hw with u|⟨rfl,u⟩
  · exact axisTest_exclusion h hl0 hd.le hu.le hw hz u
  · exact axisTest_exclusion h hl0 hd.le hu.le (exchange_one h.1 h.2.1 hw)
      (by simpa [Axis,exchangeFeatures,mul_comm] using hz) u

#print axioms axisTest
#print axioms axisTest_exclusion
#print axioms axisTest_near
#print axioms exchange_one
#print axioms limiting_axis

end
end MaisO51
