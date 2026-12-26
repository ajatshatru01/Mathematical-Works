import MaisO51.NaturalBoxes
import MaisO51.ThirdPart5

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell6 : natBoxCheck thirdTensor (boxMatrix 1 2 2) (boxMatrix 2 3 8) (boxMatrix 3 4 8) = true := by
  decide +kernel

theorem thirdCell7 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 3 4 8) (boxMatrix 6 7 16) = true := by
  decide +kernel

theorem thirdCell8 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 3 4 8) (boxMatrix 6 7 16) = true := by
  decide +kernel

theorem thirdCell9 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 3 4 8) (boxMatrix 7 8 16) = true := by
  decide +kernel

theorem ThirdPart6Proof {d h k : ℝ}
    (h0 : d ∈ Icc (1/2 : ℝ) (2/2))
    (h1 : h ∈ Icc (1/4 : ℝ) (2/4))
    (h2 : k ∈ Icc (3/8 : ℝ) (4/8)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (3/8 : ℝ) with s0|s0
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell6)) (by norm_num)
    · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [c,s0]
    · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [f,g]
  · rcases le_total k (7/16 : ℝ) with s1|s1
    · rcases le_total d (3/4 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell7)) (by norm_num)
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [f,s1]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell8)) (by norm_num)
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (3/4 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell9)) (by norm_num)
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s1,g]
      · exact ThirdPart5Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [s1],by linarith only [g]⟩

#print axioms thirdCell6
#print axioms thirdCell7
#print axioms thirdCell8
#print axioms thirdCell9
#print axioms ThirdPart6Proof

end
end MaisO51
