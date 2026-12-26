import MaisO51.LowRoot
import MaisO51.LowGrid
import MaisO51.RayGap

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem lcRA_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    shapeAffine (dual (lowAt (63/5000))) d h (lowAxis/(99999/100000)) =
      lcRA d h k := by
  norm_num [lcRA,lcRAData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,dual,lowAt,lowAxis,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem lcRM_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    shapeDisc (dual (lowAt (63/5000))) .mixed d h (d+(1-d)*k) (lowAxis/(99999/100000)) =
      lcRM d h k := by
  norm_num [lcRM,lcRMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,dual,lowAt,lowAxis,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem lcRK_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    shapeDisc (dual (lowAt (63/5000))) .common d h (d*k) (lowAxis/(99999/100000)) =
      lcRK d h k := by
  norm_num [lcRK,lcRKData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,dual,lowAt,lowAxis,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem lcFM_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    shapeDisc (lowAt (63/5000)) .mixed d h (d+(1-d)*k) lowAxis =
      lcFM d h k := by
  norm_num [lcFM,lcFMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,lowAt,lowAxis,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem lcFK_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    shapeDisc (lowAt (63/5000)) .common d h (d*k) lowAxis =
      lcFK d h k := by
  norm_num [lcFK,lcFKData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,lowAt,lowAxis,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem lcR_gap : chamberGap (dual (lowAt (63/5000))) (lowAxis/(99999/100000)) := by
  intro d h k hd hd' hh hk
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have hy : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hz : k ∈ Icc (0/1:ℝ) (1/1) := by simpa using hk
  rw [lcRK_eq hd,lcRM_eq hd]
  exact ⟨lcRKPos1 hx hy hz,lcRMPos1 hx hy hz⟩

theorem lcF_gap : chamberGap (lowAt (63/5000)) lowAxis := by
  intro d h k hd hd' hh hk
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have hy : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hz : k ∈ Icc (0/1:ℝ) (1/1) := by simpa using hk
  rw [lcFK_eq hd,lcFM_eq hd]
  exact ⟨lcFKPos1 hx hy hz,lcFMPos1 hx hy hz⟩

#print axioms lcRA_eq
#print axioms lcRM_eq
#print axioms lcRK_eq
#print axioms lcFM_eq
#print axioms lcFK_eq
#print axioms lcR_gap
#print axioms lcF_gap

end
end MaisO51
