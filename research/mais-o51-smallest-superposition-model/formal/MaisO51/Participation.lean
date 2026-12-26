import MaisO51.Slices
import MaisO51.CutBase
import MaisO51.ChartMoments

namespace MaisO51
noncomputable section
open Set MeasureTheory
variable {S I c : ℝ}

def partFloor (S : ℝ) := min (1/4) ((qVal S)^2 / (54*vVal S) * (1 - Real.sqrt 2/9))

theorem partFloor_pos (h0 : 0 < S) (h1 : S < 1) : 0 < partFloor S := by
  have hv := (vVal_bounds h0 h1).1
  have hq : 0 < qVal S := sub_pos.mpr h1
  have h : 0 < 1 - Real.sqrt 2/9 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact lt_min (by norm_num) (mul_pos (by positivity) h)

theorem weak_saving (h0 : 0 < S) (h1 : S < 1) (z : Config) (ha : 1/2 < z.w₁^2) :
    vVal S - scalarLoss S (z.w₂^2) (z.w₁*z.w₂) z.b₂ ≤ vVal S * sliceMass (z.w₁*z.w₂) := by
  have hv := (vVal_bounds h0 h1).1
  rw [sliceMass,mul_min_of_nonneg _ _ hv.le,mul_one]
  refine le_min (sub_le_self _ (scalar_nonneg _ _ _ _)) ?_
  have h : 1 - 4*(z.w₁*z.w₂)^2 ≤ (relu (1-z.w₂^2))^2 := by
    have e := mul_le_mul_of_nonneg_right ha.le (sq_nonneg z.w₂)
    rw [mul_pow,relu]
    rcases le_total 0 (1-z.w₂^2) with u|u
    · rw [max_eq_left u]
      nlinarith [sq_nonneg (z.w₂^2)]
    · rw [max_eq_right u]
      linarith
  linarith only [mul_le_mul_of_nonneg_left h hv.le,
    (scalar_lower h0 h1 (sq_nonneg z.w₂) (z.w₁*z.w₂) z.b₂).1]

theorem participation_floor (h0 : 0 < S) (h1 : S < 1) :
    partFloor S ∈ lowerBounds (participationSet S) := by
  rintro _ ⟨z,_,hz,rfl⟩
  rw [second_scalar h0 h1] at hz ⊢
  let a := z.w₁^2
  let r := z.w₁*z.w₂
  let u := scalarLoss S a r z.b₁
  let w := scalarLoss S (z.w₂^2) r z.b₂
  change partFloor S ≤ u / (vVal S-w)
  have hd : 0 < vVal S-w := sub_pos.mpr hz
  rw [le_div_iff₀ hd]
  have hv := (vVal_bounds h0 h1).1
  by_cases ha : 1/2 < a
  · have he := mul_le_mul_of_nonneg_left (weak_saving h0 h1 z ha) (partFloor_pos h0 h1).le
    apply he.trans
    apply le_trans _ (interference_bound h0 h1 a r z.b₁)
    have hk : 0 ≤ sliceMass r := le_min zero_le_one (by positivity)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hk
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le).trans
    exact le_of_eq (by field_simp; ring)
  · have he := mul_le_mul_of_nonneg_right (show partFloor S ≤ 1/4 from min_le_left _ _) hd.le
    have hx : 1/2 ≤ relu (1-a) := le_trans (by linarith) (le_max_left _ _)
    have hl : vVal S * relu (1-a)^2 ≤ u := (scalar_lower h0 h1 (sq_nonneg _) _ _).1
    have hw : 0 ≤ w := scalar_nonneg _ _ _ _
    linarith only [he,hw,hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx 2) hv.le]

def trialGain (S : ℝ) := qVal S * S^4 * (1/3 + qVal S/4)

theorem trialGain_pos (h0 : 0 < S) (h1 : S < 1) : 0 < trialGain S := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  unfold trialGain
  positivity

theorem trial_improves (h0 : 0 < S) (h1 : S < 1) {l : ℝ} (hl : 0 < l)
    (hu : l < trialGain S) : Improves S 1 l := by
  have h : Admissible ⟨S,1,l⟩ := ⟨⟨h0,h1,one_pos⟩,hl⟩
  have hch : closedChamber (weakCode .common) 1 (-1) (1-S) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith
  obtain ⟨u,v⟩ := chart_values h0 h1 one_ne_zero hch
  have e := scale_identity h one_pos (show (0:ℝ)<2 by norm_num) S S (vVal S)
  refine ⟨hl,scalePoint 1 S S 2,?_⟩
  norm_num [axisValue] at e ⊢
  rw [u,v] at e
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,
    trialGain,vVal,muVal,qVal] at e hu ⊢
  linarith

theorem participation_iff (h : RayDomain S I) (hi : I ≤ 1) (hc : Cut S I c) :
    0 < c ↔ ∃ x ∈ participationSet S, x < I := by
  have hI := h.2.2
  have e (z : Config) :
      loss ⟨S,I,0⟩ z = (∫ xy, firstError z xy ∂jointLaw S) +
        I * (∫ xy, secondError z xy ∂jointLaw S) := by
    rw [loss_scalar _ h.1 h.2.1,second_scalar h.1 h.2.1]
    simp only [mul_zero,zero_mul,add_zero]
    rfl
  have ha : axisValue S I = I*vVal S := by rw [axisValue,min_eq_right hi]
  constructor
  · intro hp
    have hl := half_pos hp
    obtain ⟨z,hz,hu⟩ := (improves_gain h hl).mp ((hc.2 _ hl).mpr (by linarith))
    have u := (gain_lt hz).mpr hu
    rw [loss_penalty,e,ha] at u
    have hn : 0 ≤ ∫ xy, firstError z xy ∂jointLaw S := integral_nonneg fun _ => sq_nonneg _
    have ht := mul_nonneg (mul_pos two_pos hl).le (sq_nonneg (z.w₁*z.w₂))
    have hv : (∫ xy, secondError z xy ∂jointLaw S) < vVal S := by
      apply (mul_lt_mul_iff_of_pos_left hI).mp
      linarith
    refine ⟨_,⟨z,hz,hv,rfl⟩,?_⟩
    rw [div_lt_iff₀ (sub_pos.mpr hv)]
    linarith
  · rintro ⟨_,⟨z,hz,hv,rfl⟩,hu⟩
    rw [div_lt_iff₀ (sub_pos.mpr hv)] at hu
    have hg : 0 < gain S I z := by
      apply (gain_lt hz).mp
      rw [e,ha]
      linarith
    have hl := half_pos hg
    exact hl.trans ((hc.2 _ hl).mp ((improves_gain h hl).mpr ⟨z,hz,by linarith⟩))

theorem trial_cut (h0 : 0 < S) (h1 : S < 1) (hc : Cut S 1 c) : trialGain S ≤ c := by
  by_contra! ht
  obtain ⟨l,hl,hu⟩ := exists_between ht
  have hv := hc.1.trans_lt hl
  exact (not_lt.mpr hl.le) ((hc.2 _ hv).mp (trial_improves h0 h1 hv hu))

theorem participation_target : ParticipationTarget := by
  intro S h0 h1
  have hc := cut_sup (S := S) (I := 1) ⟨h0,h1,one_pos⟩
  obtain ⟨x,hx,hu⟩ := (participation_iff ⟨h0,h1,one_pos⟩ le_rfl hc).mp
    ((trialGain_pos h0 h1).trans_le (trial_cut h0 h1 hc))
  have hn : (participationSet S).Nonempty := ⟨x,hx⟩
  have hb : BddBelow (participationSet S) := ⟨_,participation_floor h0 h1⟩
  have hf := le_csInf hn (participation_floor h0 h1)
  refine ⟨hn,hb,(partFloor_pos h0 h1).trans_le hf,(csInf_le hb hx).trans_lt hu,hf,?_,
    fun _ h => trial_cut h0 h1 h⟩
  intro I c hi hc
  have h : RayDomain S I := ⟨h0,h1,hi⟩
  rw [csInf_lt_iff hb hn]
  rcases le_total I 1 with he | he
  · have hu : I ≤ 1/I := he.trans ((le_div_iff₀ hi).mpr (by simpa))
    rw [min_eq_left hu]
    exact participation_iff h he hc
  · have hu : 1/I ≤ 1 := (div_le_iff₀ hi).mpr (by simpa)
    rw [min_eq_right (hu.trans he),← participation_iff ⟨h0,h1,one_div_pos.mpr hi⟩ hu (cut_swap h hc)]
    exact (div_pos_iff_of_pos_right hi).symm

#print axioms partFloor
#print axioms partFloor_pos
#print axioms weak_saving
#print axioms participation_floor
#print axioms trialGain
#print axioms trialGain_pos
#print axioms trial_improves
#print axioms participation_iff
#print axioms trial_cut
#print axioms participation_target

end
end MaisO51
