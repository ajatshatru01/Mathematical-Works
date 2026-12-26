import MaisO51.NaturalBoxes
import MaisO51.ThirdPart16
import MaisO51.ThirdPart17

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell66 : natBoxCheck thirdTensor (boxMatrix 6 7 16) (boxMatrix 10 11 16) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem thirdCell203 : natBoxCheck thirdTensor (boxMatrix 14 15 32) (boxMatrix 10 11 16) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell204 : natBoxCheck thirdTensor (boxMatrix 30 31 64) (boxMatrix 20 21 32) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell205 : natBoxCheck thirdTensor (boxMatrix 31 32 64) (boxMatrix 20 21 32) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell206 : natBoxCheck thirdTensor (boxMatrix 30 31 64) (boxMatrix 21 22 32) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell207 : natBoxCheck thirdTensor (boxMatrix 31 32 64) (boxMatrix 21 22 32) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem ThirdPart18Proof {d h k : ℝ}
    (h0 : d ∈ Icc (3/8 : ℝ) (4/8))
    (h1 : h ∈ Icc (10/16 : ℝ) (11/16))
    (h2 : k ∈ Icc (0/4 : ℝ) (1/4)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total d (7/16 : ℝ) with s0|s0
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell66)) (by norm_num)
    · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [a,s0]
    · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [c,e]
    · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,g]
  · rcases le_total k (1/8 : ℝ) with s1|s1
    · rcases le_total d (15/32 : ℝ) with s2|s2
      · exact ThirdPart16Proof ⟨by linarith only [s0],by linarith only [s2]⟩ ⟨by linarith only [c],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
      · exact ThirdPart17Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
    · rcases le_total d (15/32 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell203)) (by norm_num)
        · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [s0,s2]
        · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total h (21/32 : ℝ) with s3|s3
        · rcases le_total d (31/64 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell204)) (by norm_num)
            · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s3]
            · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s1,g]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell205)) (by norm_num)
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s3]
            · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s1,g]
        · rcases le_total d (31/64 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell206)) (by norm_num)
            · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s1,g]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell207)) (by norm_num)
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s1,g]

#print axioms thirdCell66
#print axioms thirdCell203
#print axioms thirdCell204
#print axioms thirdCell205
#print axioms thirdCell206
#print axioms thirdCell207
#print axioms ThirdPart18Proof

end
end MaisO51
