import MaisO51.ActData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096


theorem act_last {α : Type} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl

theorem act_row0 (y : CubeSpace 3) :
    cubeStep actP actD y 0 =
    y 0 - actWeight (actResidual (actPoint y)) 0 / actRadius := by
  norm_num [cubeStep,actP,actD,cubeEval,cubeMono,List.foldr,actWeight,actResidual,
    actPoint,actEq0,actEq1,actEq2,actCenter,actRadius,act_last]
  ring

theorem act_row1 (y : CubeSpace 3) :
    cubeStep actP actD y 1 =
    y 1 - actWeight (actResidual (actPoint y)) 1 / actRadius := by
  norm_num [cubeStep,actP,actD,cubeEval,cubeMono,List.foldr,actWeight,actResidual,
    actPoint,actEq0,actEq1,actEq2,actCenter,actRadius,act_last]
  ring

theorem act_row2 (y : CubeSpace 3) :
    cubeStep actP actD y 2 =
    y 2 - actWeight (actResidual (actPoint y)) 2 / actRadius := by
  norm_num [cubeStep,actP,actD,cubeEval,cubeMono,List.foldr,actWeight,actResidual,
    actPoint,actEq0,actEq1,actEq2,actCenter,actRadius,act_last]
  ring

theorem act_fixed (y : CubeSpace 3) :
    cubeStep actP actD y = y ↔ actResidual (actPoint y) = 0 := by
  have h (i : Fin 3) : cubeStep actP actD y i =
      y i - actWeight (actResidual (actPoint y)) i / actRadius := by
    fin_cases i
    · exact act_row0 y
    · exact act_row1 y
    · exact act_row2 y
  rw [← act_weight_zero]
  have hr : actRadius ≠ 0 := by norm_num [actRadius,act_last]
  simp only [funext_iff,h,sub_eq_self,div_eq_zero_iff,hr,or_false,Pi.zero_apply]

theorem act_root_unique : ∃! y, inCube y ∧ actResidual (actPoint y) = 0 := by
  simp_rw [← act_fixed]
  exact act_step_unique

#print axioms act_last
#print axioms act_row0
#print axioms act_row1
#print axioms act_row2
#print axioms act_fixed
#print axioms act_root_unique

end
end MaisO51
