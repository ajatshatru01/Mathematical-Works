import MaisO51.NaturalBoxes
import MaisO51.ThirdPart6

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell2 : natBoxCheck thirdTensor (boxMatrix 1 2 2) (boxMatrix 0 1 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell3 : natBoxCheck thirdTensor (boxMatrix 1 2 2) (boxMatrix 1 2 4) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem thirdCell4 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 1 2 4) (boxMatrix 2 3 8) = true := by
  decide +kernel

theorem thirdCell5 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 1 2 4) (boxMatrix 2 3 8) = true := by
  decide +kernel

theorem ThirdPart7Proof {d h k : ℝ}
    (h0 : d ∈ Icc (1/2 : ℝ) (2/2))
    (h1 : h ∈ Icc (0/2 : ℝ) (1/2))
    (h2 : k ∈ Icc (0/2 : ℝ) (1/2)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (1/4 : ℝ) with s0|s0
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell2)) (by norm_num)
    · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [c,s0]
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,g]
  · rcases le_total k (1/4 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell3)) (by norm_num)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total k (3/8 : ℝ) with s2|s2
      · rcases le_total d (3/4 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell4)) (by norm_num)
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s3]
          · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [s1,s2]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell5)) (by norm_num)
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s3,b]
          · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [s1,s2]
      · exact ThirdPart6Proof ⟨by linarith only [a],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [s2],by linarith only [g]⟩

#print axioms thirdCell2
#print axioms thirdCell3
#print axioms thirdCell4
#print axioms thirdCell5
#print axioms ThirdPart7Proof

end
end MaisO51
