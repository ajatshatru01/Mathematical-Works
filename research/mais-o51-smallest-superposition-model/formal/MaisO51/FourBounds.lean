import MaisO51.FourForward
import MaisO51.FourMixedData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem fwMix_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    fwMix d h k = shapeDisc fourP .mixed d h (d+(1-d)*k) (10364756/1000000000) := by
    norm_num [fwMix,fwMixData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,fourP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem fwLow_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    fwLow d h k = shapeDisc fourP .mixed d h (d+(1-d)*k) (103/10000) := by
    norm_num [fwLow,fwLowData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,fourP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem fw_local {d h k : ℝ} (hd : 0 < d) (hd' : d < 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hk : k ∈ Icc (0:ℝ) 1)
    (hn : shapeDisc fourP .mixed d h (d+(1-d)*k) (10364756/1000000000) < 0) :
    (d ∈ Icc (13/20:ℝ) (37/50) ∧ h ∈ Icc (49/50:ℝ) 1 ∧ k ∈ Icc (13/20:ℝ) (81/100)) ∧
    0 < shapeDisc fourP .mixed d h (d+(1-d)*k) (103/10000) := by
  rw [← fwMix_eq hd] at hn
  have h1 : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have h2 : k ∈ Icc (0/1:ℝ) (1/1) := by simpa using hk
  have a : d ∈ Icc (13/20:ℝ) (37/50) := by
    constructor
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fwMixPos1 ⟨by simpa using hd.le,e.le⟩ h1 h2)
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fwMixPos2 ⟨e.le,by simpa using hd'.le⟩ h1 h2)
  have b : h ∈ Icc (49/50:ℝ) (1/1) := by
    refine ⟨le_of_not_gt ?_,h1.2⟩
    intro e
    exact lt_asymm hn (fwMixPos3 a ⟨h1.1,e.le⟩ h2)
  have c : k ∈ Icc (13/20:ℝ) (81/100) := by
    constructor
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fwMixPos4 a b ⟨h2.1,e.le⟩)
    · apply le_of_not_gt
      intro e
      exact lt_asymm hn (fwMixPos5 a b ⟨e.le,h2.2⟩)
  rw [← fwLow_eq hd]
  exact ⟨⟨a,⟨b.1,hh.2⟩,c⟩,fwLowPos1 a b c⟩

#print axioms fwMix_eq
#print axioms fwLow_eq
#print axioms fw_local

end
end MaisO51
