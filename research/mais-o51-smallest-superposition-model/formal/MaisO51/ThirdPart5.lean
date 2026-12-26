import MaisO51.NaturalBoxes
import MaisO51.ThirdPart4

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell10 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 6 7 16) (boxMatrix 7 8 16) = true := by
  decide +kernel

theorem thirdCell11 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 7 8 16) (boxMatrix 14 15 32) = true := by
  decide +kernel

theorem thirdCell12 : natBoxCheck thirdTensor (boxMatrix 7 8 8) (boxMatrix 14 15 32) (boxMatrix 14 15 32) = true := by
  decide +kernel

theorem thirdCell13 : natBoxCheck thirdTensor (boxMatrix 14 15 16) (boxMatrix 15 16 32) (boxMatrix 14 15 32) = true := by
  decide +kernel

theorem thirdCell14 : natBoxCheck thirdTensor (boxMatrix 15 16 16) (boxMatrix 15 16 32) (boxMatrix 14 15 32) = true := by
  decide +kernel

theorem thirdCell15 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 7 8 16) (boxMatrix 15 16 32) = true := by
  decide +kernel

theorem ThirdPart5Proof {d h k : ℝ}
    (h0 : d ∈ Icc (3/4 : ℝ) (4/4))
    (h1 : h ∈ Icc (3/8 : ℝ) (4/8))
    (h2 : k ∈ Icc (7/16 : ℝ) (8/16)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (7/16 : ℝ) with s0|s0
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell10)) (by norm_num)
    · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [c,s0]
    · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [f,g]
  · rcases le_total k (15/32 : ℝ) with s1|s1
    · rcases le_total d (7/8 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell11)) (by norm_num)
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [f,s1]
      · rcases le_total h (15/32 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell12)) (by norm_num)
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [s0,s3]
          · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [f,s1]
        · rcases le_total d (15/16 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell13)) (by norm_num)
            · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [f,s1]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell14)) (by norm_num)
            · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (7/8 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell15)) (by norm_num)
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s1,g]
      · exact ThirdPart4Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [s1],by linarith only [g]⟩

#print axioms thirdCell10
#print axioms thirdCell11
#print axioms thirdCell12
#print axioms thirdCell13
#print axioms thirdCell14
#print axioms thirdCell15
#print axioms ThirdPart5Proof

end
end MaisO51
