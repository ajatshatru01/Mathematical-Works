import MaisO51.TieShape
import MaisO51.TieSmallData
import MaisO51.TieOuterData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem common_tie_near {d h k : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc (0:ℝ) d)
    (hg : tiePairGap .common d h k (33386/1000000) < 0) :
    d ∈ Icc (19/20:ℝ) 1 ∧ h ∈ Icc (77/100:ℝ) (41/50) ∧ k ∈ Icc (77/100:ℝ) (41/50) := by
  have hl : 19/20 ≤ d := by
    by_contra! hn
    have hu : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    have hp := tieSmallPos1 (d:=d) (h:=h) (k:=k/d) (by simpa only [div_one,mem_Icc] using And.intro hd.le hn.le)
      (by simpa only [div_one,mem_Icc] using hh) (by simpa only [div_one,mem_Icc] using hu)
    have he (u : ℝ) : tieSmall d h u = d^2*tiePairGap .common d h (d*u) (33386/1000000) := by
      norm_num [tieSmall,tieSmallData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tiePairGap,tiePairA,tiePairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
      field_simp
      ring
    rw [he,mul_div_cancel₀ _ hd.ne'] at hp
    exact not_le.mpr hp (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hg.le)
  have he : tieOuter d h k = d^4*tiePairGap .common d h k (33386/1000000) := by
    norm_num [tieOuter,tieOuterData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tiePairGap,tiePairA,tiePairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have hn : ¬ 0 < tieOuter d h k := by
    rw [he]
    exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg.le)
  have a : d ∈ Icc (19/20:ℝ) (1/1) := ⟨hl,by simpa using hd'⟩
  have b : k ∈ Icc (0/1:ℝ) (1/1) := by simpa only [div_one,mem_Icc] using And.intro hk.1 (hk.2.trans hd')
  have c : h ∈ Icc (77/100:ℝ) (41/50) := by
    constructor
    · apply le_of_not_gt
      intro hlt
      exact hn (tieOuterPos1 a ⟨by simpa using hh.1,hlt.le⟩ b)
    · apply le_of_not_gt
      intro hlt
      exact hn (tieOuterPos2 a ⟨hlt.le,by simpa using hh.2⟩ b)
  refine ⟨⟨hl,hd'⟩,c,?_,?_⟩
  · apply le_of_not_gt
    intro hlt
    exact hn (tieOuterPos3 a c ⟨b.1,hlt.le⟩)
  · apply le_of_not_gt
    intro hlt
    exact hn (tieOuterPos4 a c ⟨hlt.le,b.2⟩)

#print axioms common_tie_near

end
end MaisO51
