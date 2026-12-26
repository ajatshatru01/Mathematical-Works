import MaisO51.NaturalBoxes
import MaisO51.ThirdPart3

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell16 : natBoxCheck thirdTensor (boxMatrix 7 8 8) (boxMatrix 14 15 32) (boxMatrix 15 16 32) = true := by
  decide +kernel

theorem thirdCell17 : natBoxCheck thirdTensor (boxMatrix 14 15 16) (boxMatrix 15 16 32) (boxMatrix 15 16 32) = true := by
  decide +kernel

theorem thirdCell45 : natBoxCheck thirdTensor (boxMatrix 30 31 32) (boxMatrix 31 32 64) (boxMatrix 30 31 64) = true := by
  decide +kernel

theorem thirdCell46 : natBoxCheck thirdTensor (boxMatrix 31 32 32) (boxMatrix 31 32 64) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell47 : natBoxCheck thirdTensor (boxMatrix 62 63 64) (boxMatrix 62 63 128) (boxMatrix 61 62 128) = true := by
  decide +kernel

theorem thirdCell48 : natBoxCheck thirdTensor (boxMatrix 62 63 64) (boxMatrix 63 64 128) (boxMatrix 61 62 128) = true := by
  decide +kernel

theorem thirdCell49 : natBoxCheck thirdTensor (boxMatrix 63 64 64) (boxMatrix 31 32 64) (boxMatrix 61 62 128) = true := by
  decide +kernel

theorem thirdCell50 : natBoxCheck thirdTensor (boxMatrix 30 31 32) (boxMatrix 31 32 64) (boxMatrix 31 32 64) = true := by
  decide +kernel

theorem thirdCell51 : natBoxCheck thirdTensor (boxMatrix 31 32 32) (boxMatrix 31 32 64) (boxMatrix 31 32 64) = true := by
  decide +kernel

theorem ThirdPart4Proof {d h k : ℝ}
    (h0 : d ∈ Icc (7/8 : ℝ) (8/8))
    (h1 : h ∈ Icc (7/16 : ℝ) (8/16))
    (h2 : k ∈ Icc (15/32 : ℝ) (16/32)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (15/32 : ℝ) with s0|s0
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell16)) (by norm_num)
    · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [c,s0]
    · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [f,g]
  · rcases le_total d (15/16 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell17)) (by norm_num)
      · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [f,g]
    · rcases le_total h (31/64 : ℝ) with s2|s2
      · exact ThirdPart3Proof ⟨by linarith only [s1],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [s2]⟩ ⟨by linarith only [f],by linarith only [g]⟩
      · rcases le_total k (31/64 : ℝ) with s3|s3
        · rcases le_total d (31/32 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell45)) (by norm_num)
            · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith only [s1,s4]
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [f,s3]
          · rcases le_total k (61/128 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell46)) (by norm_num)
              · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,e]
              · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s5]
            · rcases le_total d (63/64 : ℝ) with s6|s6
              · rcases le_total h (63/128 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell47)) (by norm_num)
                  · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [s4,s6]
                  · apply box_matrix_test 62 63 128 <;> norm_num <;> linarith only [s2,s7]
                  · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s5,s3]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell48)) (by norm_num)
                  · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [s4,s6]
                  · apply box_matrix_test 63 64 128 <;> norm_num <;> linarith only [s7,e]
                  · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s5,s3]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell49)) (by norm_num)
                · apply box_matrix_test 63 64 64 <;> norm_num <;> linarith only [s6,b]
                · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,e]
                · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s5,s3]
        · rcases le_total d (31/32 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell50)) (by norm_num)
            · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith only [s1,s4]
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s3,g]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell51)) (by norm_num)
            · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s3,g]

#print axioms thirdCell16
#print axioms thirdCell17
#print axioms thirdCell45
#print axioms thirdCell46
#print axioms thirdCell47
#print axioms thirdCell48
#print axioms thirdCell49
#print axioms thirdCell50
#print axioms thirdCell51
#print axioms ThirdPart4Proof

end
end MaisO51
