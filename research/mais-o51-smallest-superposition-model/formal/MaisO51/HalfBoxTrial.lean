import MaisO51.BoxMatrix

namespace MaisO51
noncomputable section
open Set


def halfAffineTensor : List BoxTerm := [(-3125, 6, 8, 0), (-62500, 5, 4, 0), (150000, 4, 5, 0), (-112500, 4, 4, 0), (227000, 4, 0, 0), (-207900, 3, 4, 0), (1500000, 3, 1, 0), (-1125000, 3, 0, 0), (-431600, 2, 3, 0), (3379200, 2, 2, 0), (-5068800, 2, 1, 0), (2083384, 2, 0, 0), (-189600, 1, 1, 0), (142200, 1, 0, 0), (63200, 0, 0, 0)]

def unitGrid := boxMatrix 0 1 1

theorem unit_box {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : BoxTest unitGrid x := by
  apply box_matrix_test 0 1 1 <;> norm_num <;> first | exact hx.1 | exact hx.2

theorem rejects_face :
    boxCheck [(1,1,0,0)] unitGrid unitGrid unitGrid = false := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem half_affine_check :
    boxCheck halfAffineTensor unitGrid unitGrid unitGrid = true := by decide +kernel

#print axioms halfAffineTensor
#print axioms unitGrid
#print axioms unit_box
#print axioms rejects_face
#print axioms half_affine_check

end
end MaisO51
