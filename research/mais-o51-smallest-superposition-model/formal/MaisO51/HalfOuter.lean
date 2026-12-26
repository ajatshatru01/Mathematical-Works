import MaisO51.HalfShape
import MaisO51.SmallBoxes
import MaisO51.OuterBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem common_half_near {d h k : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) d)
    (hg : pairGap .common d h k (727/3000) < 0) :
    d ∈ Icc (9/10:ℝ) 1 ∧ h ∈ Icc (3/4:ℝ) (7/8) ∧ k ∈ Icc (3/4:ℝ) (7/8) := by
  have hl : 9/10 ≤ d := by
    by_contra! hn
    have hu : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    have hp := smallShapePos1 (d:=d) (h:=h) (k:=k/d) (by simpa only [div_one,mem_Icc] using And.intro hd.le hn.le)
      (by simpa only [div_one,mem_Icc] using hh) (by simpa only [div_one,mem_Icc] using hu)
    have he (u : ℝ) : smallShape d h u = d^2*pairGap .common d h (d*u) (727/3000) := by
      norm_num [smallShape,smallShapeData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      pairGap,pairA,pairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
      field_simp
      ring
    rw [he,mul_div_cancel₀ _ hd.ne'] at hp
    exact not_le.mpr hp (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hg.le)
  have he : outerShape d h k = d^4*pairGap .common d h k (727/3000) := by
    norm_num [outerShape,outerShapeData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      pairGap,pairA,pairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have hn : ¬ 0 < outerShape d h k := by
    rw [he]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg.le)
  have a : d ∈ Icc (9/10:ℝ) (1/1) := ⟨hl,by simpa using hd'⟩
  have b : k ∈ Icc (0/1:ℝ) (1/1) := by simpa only [div_one,mem_Icc] using And.intro hk.1 (hk.2.trans hd')
  have c : h ∈ Icc (3/4:ℝ) (7/8) := by
    constructor
    · apply le_of_not_gt
      intro hlt
      exact hn (outerShapePos1 a ⟨by simpa using hh.1,hlt.le⟩ b)
    · apply le_of_not_gt
      intro hlt
      exact hn (outerShapePos2 a ⟨hlt.le,by simpa using hh.2⟩ b)
  refine ⟨⟨hl,hd'⟩,c,?_,?_⟩
  · apply le_of_not_gt
    intro hlt
    exact hn (outerShapePos3 a c ⟨b.1,hlt.le⟩)
  · apply le_of_not_gt
    intro hlt
    exact hn (outerShapePos4 a c ⟨hlt.le,b.2⟩)

#print axioms common_half_near

end
end MaisO51
