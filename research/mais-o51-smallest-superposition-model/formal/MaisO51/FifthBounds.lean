import MaisO51.FifthShape
import MaisO51.FifthOtherData
import MaisO51.FifthAffineData
import MaisO51.FifthHessian

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem mixed_fifth_pos {d h k : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc d 1) :
    0 < fifthDisc .mixed d h k (106592617/1000000000) := by
  have he (u : ℝ) : fifthMixed d h u = fifthDisc .mixed d h (d+(1-d)*u) (106592617/1000000000) := by
    norm_num [fifthMixed,fifthMixedData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fifthDisc,fifthA,fifthB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have ht := sub_pos.mpr hd'
  have hu : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hk.1) ht.le,(div_le_one ht).mpr (by linarith [hk.2])⟩
  have hp := fifthMixedPos1 (d:=d) (h:=h) (k:=(k-d)/(1-d))
    (by norm_num; exact ⟨hd.le,hd'.le⟩) (by simpa using hh) (by simpa using hu)
  rw [he,mul_div_cancel₀ _ ht.ne',show d+(k-d) = k by ring] at hp
  exact hp

theorem common_fifth_pos {d h k : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) d) :
    0 < fifthDisc .common d h k (106592617/1000000000) := by
  have hu : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
  have hp := fifthSmallPos1 (d:=d) (h:=h) (k:=k/d) (by norm_num; exact ⟨hd.le,hd'⟩)
    (by simpa using hh) (by simpa using hu)
  have he (u : ℝ) : fifthSmall d h u = fifthDisc .common d h (d*u) (106592617/1000000000) := by
    norm_num [fifthSmall,fifthSmallData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fifthDisc,fifthA,fifthB,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  rwa [he,mul_div_cancel₀ _ hd.ne'] at hp

theorem affine_fifth_box {d h : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hn : fifthF d h (106592617/1000000000) < 0) :
    (d ∈ Icc (1/5:ℝ) (21/100) ∧ h ∈ Icc (61/100:ℝ) (16/25)) ∧
    0 < fifthF d h (106/1000) := by
  have he : fifthAffine d h 0 = fifthF d h (106592617/1000000000) := by
    norm_num [fifthAffine,fifthAffineData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fifthF,fifthA0,fifthB0,fifthR,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  rw [← he] at hn
  have hu : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hz : (0:ℝ) ∈ Icc (0/1:ℝ) (1/1) := by norm_num
  have ha : d ∈ Icc (1/5:ℝ) (21/100) := by
    constructor
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fifthAffinePos1 ⟨by simpa using hd.le,e.le⟩ hu hz)
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fifthAffinePos2 ⟨e.le,by simpa using hd'⟩ hu hz)
  have hb : h ∈ Icc (61/100:ℝ) (16/25) := by
    constructor
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fifthAffinePos3 ha ⟨hu.1,e.le⟩ hz)
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fifthAffinePos4 ha ⟨e.le,hu.2⟩ hz)
  refine ⟨⟨ha,hb⟩,?_⟩
  have e : fifthUpper d h 0 = fifthF d h (106/1000) := by
    norm_num [fifthUpper,fifthUpperData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fifthF,fifthA0,fifthB0,fifthR,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  rw [← e]
  exact fifthUpperPos1 ha hb hz

#print axioms mixed_fifth_pos
#print axioms common_fifth_pos
#print axioms affine_fifth_box

end
end MaisO51
