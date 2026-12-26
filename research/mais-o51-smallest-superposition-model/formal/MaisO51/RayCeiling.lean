import MaisO51.RayGap
import MaisO51.RayCeilingData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem rayFK_eq {d : ℝ} (hd : 0 < d) (l h k : ℝ) :
    shapeDisc (coAt l) .common d h (d*k) (287/6000) =
      rayFK d h k + d^2*8*(411/2000)*l := by
  norm_num [rayFK,rayFKData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeA,shapeB,shapeDisc,shapeC,coAt,qVal,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem rayFM_eq {d : ℝ} (hd : 0 < d) (l h k : ℝ) :
    shapeDisc (coAt l) .mixed d h (d+(1-d)*k) (287/6000) =
      rayFM d h k + d^2*8*(411/2000)*l := by
  norm_num [rayFM,rayFMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeA,shapeB,shapeDisc,shapeC,coAt,qVal,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem rayRK_eq {d : ℝ} (hd : 0 < d) (l h k : ℝ) :
    shapeDisc (dual (coAt l)) .common d h (d*k) ((287/6000)/(9/10)) =
      rayRK d h k + d^2*8*(411/2000)*l/(9/10)^2 := by
  norm_num [rayRK,rayRKData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeA,shapeB,shapeDisc,shapeC,dual,coAt,qVal,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem rayRM_eq {d : ℝ} (hd : 0 < d) (l h k : ℝ) :
    shapeDisc (dual (coAt l)) .mixed d h (d+(1-d)*k) ((287/6000)/(9/10)) =
      rayRM d h k + d^2*8*(411/2000)*l/(9/10)^2 := by
  norm_num [rayRM,rayRMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeA,shapeB,shapeDisc,shapeC,dual,coAt,qVal,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem rayF_gap {l : ℝ} (hl : 0 < l) : chamberGap (coAt l) (287/6000) := by
  intro d h k hd hd' hh hk
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have hy : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hz : k ∈ Icc (0/1:ℝ) (1/1) := by simpa using hk
  rw [rayFK_eq hd,rayFM_eq hd]
  exact ⟨add_pos (rayFKPos1 hx hy hz) (by positivity),add_pos (rayFMPos1 hx hy hz) (by positivity)⟩

theorem rayR_gap {l : ℝ} (hl : 0 < l) : chamberGap (dual (coAt l)) ((287/6000)/(9/10)) := by
  intro d h k hd hd' hh hk
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have hy : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hz : k ∈ Icc (0/1:ℝ) (1/1) := by simpa using hk
  rw [rayRK_eq hd,rayRM_eq hd]
  exact ⟨add_pos (rayRKPos1 hx hy hz) (by positivity),add_pos (rayRMPos1 hx hy hz) (by positivity)⟩

#print axioms rayFK_eq
#print axioms rayFM_eq
#print axioms rayRK_eq
#print axioms rayRM_eq
#print axioms rayF_gap
#print axioms rayR_gap

end
end MaisO51
