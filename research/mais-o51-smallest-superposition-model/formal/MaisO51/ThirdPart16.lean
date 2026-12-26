import MaisO51.NaturalBoxes
import MaisO51.ThirdPart15

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell67 : natBoxCheck thirdTensor (boxMatrix 28 29 64) (boxMatrix 20 21 32) (boxMatrix 0 1 16) = true := by
  decide +kernel

theorem thirdCell68 : natBoxCheck thirdTensor (boxMatrix 58 59 128) (boxMatrix 20 21 32) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell69 : natBoxCheck thirdTensor (boxMatrix 58 59 128) (boxMatrix 20 21 32) (boxMatrix 1 2 32) = true := by
  decide +kernel

theorem thirdCell70 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 20 21 32) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell71 : natBoxCheck thirdTensor (boxMatrix 118 119 256) (boxMatrix 20 21 32) (boxMatrix 2 3 64) = true := by
  decide +kernel

theorem thirdCell72 : natBoxCheck thirdTensor (boxMatrix 118 119 256) (boxMatrix 20 21 32) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell73 : natBoxCheck thirdTensor (boxMatrix 119 120 256) (boxMatrix 20 21 32) (boxMatrix 1 2 32) = true := by
  decide +kernel

theorem thirdCell74 : natBoxCheck thirdTensor (boxMatrix 28 29 64) (boxMatrix 20 21 32) (boxMatrix 1 2 16) = true := by
  decide +kernel

theorem thirdCell75 : natBoxCheck thirdTensor (boxMatrix 58 59 128) (boxMatrix 20 21 32) (boxMatrix 1 2 16) = true := by
  decide +kernel

theorem thirdCell76 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 20 21 32) (boxMatrix 2 3 32) = true := by
  decide +kernel

theorem thirdCell77 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 20 21 32) (boxMatrix 3 4 32) = true := by
  decide +kernel

theorem thirdCell78 : natBoxCheck thirdTensor (boxMatrix 56 57 128) (boxMatrix 42 43 64) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell79 : natBoxCheck thirdTensor (boxMatrix 57 58 128) (boxMatrix 84 85 128) (boxMatrix 0 1 64) = true := by
  decide +kernel

theorem thirdCell80 : natBoxCheck thirdTensor (boxMatrix 57 58 128) (boxMatrix 85 86 128) (boxMatrix 0 1 64) = true := by
  decide +kernel

theorem thirdCell81 : natBoxCheck thirdTensor (boxMatrix 57 58 128) (boxMatrix 84 85 128) (boxMatrix 1 2 64) = true := by
  decide +kernel

theorem thirdCell82 : natBoxCheck thirdTensor (boxMatrix 57 58 128) (boxMatrix 85 86 128) (boxMatrix 1 2 64) = true := by
  decide +kernel

theorem thirdCell83 : natBoxCheck thirdTensor (boxMatrix 28 29 64) (boxMatrix 42 43 64) (boxMatrix 1 2 32) = true := by
  decide +kernel

theorem thirdCell84 : natBoxCheck thirdTensor (boxMatrix 56 57 128) (boxMatrix 43 44 64) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell85 : natBoxCheck thirdTensor (boxMatrix 57 58 128) (boxMatrix 43 44 64) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell86 : natBoxCheck thirdTensor (boxMatrix 28 29 64) (boxMatrix 43 44 64) (boxMatrix 1 2 32) = true := by
  decide +kernel

theorem thirdCell181 : natBoxCheck thirdTensor (boxMatrix 28 29 64) (boxMatrix 21 22 32) (boxMatrix 1 2 16) = true := by
  decide +kernel

theorem thirdCell182 : natBoxCheck thirdTensor (boxMatrix 58 59 128) (boxMatrix 21 22 32) (boxMatrix 1 2 16) = true := by
  decide +kernel

theorem thirdCell183 : natBoxCheck thirdTensor (boxMatrix 118 119 256) (boxMatrix 84 85 128) (boxMatrix 2 3 32) = true := by
  decide +kernel

theorem thirdCell184 : natBoxCheck thirdTensor (boxMatrix 118 119 256) (boxMatrix 85 86 128) (boxMatrix 2 3 32) = true := by
  decide +kernel

theorem thirdCell185 : natBoxCheck thirdTensor (boxMatrix 119 120 256) (boxMatrix 84 85 128) (boxMatrix 4 5 64) = true := by
  decide +kernel

theorem thirdCell186 : natBoxCheck thirdTensor (boxMatrix 119 120 256) (boxMatrix 84 85 128) (boxMatrix 5 6 64) = true := by
  decide +kernel

theorem thirdCell187 : natBoxCheck thirdTensor (boxMatrix 119 120 256) (boxMatrix 85 86 128) (boxMatrix 2 3 32) = true := by
  decide +kernel

theorem thirdCell188 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 43 44 64) (boxMatrix 2 3 32) = true := by
  decide +kernel

theorem thirdCell189 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 21 22 32) (boxMatrix 3 4 32) = true := by
  decide +kernel

theorem ThirdPart16Proof {d h k : ℝ}
    (h0 : d ∈ Icc (14/32 : ℝ) (15/32))
    (h1 : h ∈ Icc (10/16 : ℝ) (11/16))
    (h2 : k ∈ Icc (0/8 : ℝ) (1/8)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (21/32 : ℝ) with s0|s0
  · rcases le_total k (1/16 : ℝ) with s1|s1
    · rcases le_total d (29/64 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell67)) (by norm_num)
        · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 0 1 16 <;> norm_num <;> linarith only [f,s1]
      · rcases le_total d (59/128 : ℝ) with s3|s3
        · rcases le_total k (1/32 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell68)) (by norm_num)
            · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith only [s2,s3]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell69)) (by norm_num)
            · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith only [s2,s3]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 1 2 32 <;> norm_num <;> linarith only [s4,s1]
        · rcases le_total k (1/32 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell70)) (by norm_num)
            · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s3,b]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s4]
          · rcases le_total d (119/256 : ℝ) with s5|s5
            · rcases le_total k (3/64 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell71)) (by norm_num)
                · apply box_matrix_test 118 119 256 <;> norm_num <;> linarith only [s3,s5]
                · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
                · apply box_matrix_test 2 3 64 <;> norm_num <;> linarith only [s4,s6]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell72)) (by norm_num)
                · apply box_matrix_test 118 119 256 <;> norm_num <;> linarith only [s3,s5]
                · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
                · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s6,s1]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell73)) (by norm_num)
              · apply box_matrix_test 119 120 256 <;> norm_num <;> linarith only [s5,b]
              · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 1 2 32 <;> norm_num <;> linarith only [s4,s1]
    · rcases le_total d (29/64 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell74)) (by norm_num)
        · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 1 2 16 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total d (59/128 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell75)) (by norm_num)
          · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith only [s2,s3]
          · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
          · apply box_matrix_test 1 2 16 <;> norm_num <;> linarith only [s1,g]
        · rcases le_total k (3/32 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell76)) (by norm_num)
            · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s3,b]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 2 3 32 <;> norm_num <;> linarith only [s1,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell77)) (by norm_num)
            · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s3,b]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 3 4 32 <;> norm_num <;> linarith only [s4,g]
  · rcases le_total k (1/16 : ℝ) with s1|s1
    · rcases le_total d (29/64 : ℝ) with s2|s2
      · rcases le_total h (43/64 : ℝ) with s3|s3
        · rcases le_total k (1/32 : ℝ) with s4|s4
          · rcases le_total d (57/128 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell78)) (by norm_num)
              · apply box_matrix_test 56 57 128 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 42 43 64 <;> norm_num <;> linarith only [s0,s3]
              · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s4]
            · rcases le_total k (1/64 : ℝ) with s6|s6
              · rcases le_total h (85/128 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell79)) (by norm_num)
                  · apply box_matrix_test 57 58 128 <;> norm_num <;> linarith only [s5,s2]
                  · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [s0,s7]
                  · apply box_matrix_test 0 1 64 <;> norm_num <;> linarith only [f,s6]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell80)) (by norm_num)
                  · apply box_matrix_test 57 58 128 <;> norm_num <;> linarith only [s5,s2]
                  · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s7,s3]
                  · apply box_matrix_test 0 1 64 <;> norm_num <;> linarith only [f,s6]
              · rcases le_total h (85/128 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell81)) (by norm_num)
                  · apply box_matrix_test 57 58 128 <;> norm_num <;> linarith only [s5,s2]
                  · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [s0,s7]
                  · apply box_matrix_test 1 2 64 <;> norm_num <;> linarith only [s6,s4]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell82)) (by norm_num)
                  · apply box_matrix_test 57 58 128 <;> norm_num <;> linarith only [s5,s2]
                  · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s7,s3]
                  · apply box_matrix_test 1 2 64 <;> norm_num <;> linarith only [s6,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell83)) (by norm_num)
            · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 42 43 64 <;> norm_num <;> linarith only [s0,s3]
            · apply box_matrix_test 1 2 32 <;> norm_num <;> linarith only [s4,s1]
        · rcases le_total k (1/32 : ℝ) with s4|s4
          · rcases le_total d (57/128 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell84)) (by norm_num)
              · apply box_matrix_test 56 57 128 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s3,e]
              · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s4]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell85)) (by norm_num)
              · apply box_matrix_test 57 58 128 <;> norm_num <;> linarith only [s5,s2]
              · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s3,e]
              · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell86)) (by norm_num)
            · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 1 2 32 <;> norm_num <;> linarith only [s4,s1]
      · exact ThirdPart15Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
    · rcases le_total d (29/64 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell181)) (by norm_num)
        · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 1 2 16 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total d (59/128 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell182)) (by norm_num)
          · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith only [s2,s3]
          · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 1 2 16 <;> norm_num <;> linarith only [s1,g]
        · rcases le_total k (3/32 : ℝ) with s4|s4
          · rcases le_total h (43/64 : ℝ) with s5|s5
            · rcases le_total d (119/256 : ℝ) with s6|s6
              · rcases le_total h (85/128 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell183)) (by norm_num)
                  · apply box_matrix_test 118 119 256 <;> norm_num <;> linarith only [s3,s6]
                  · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [s0,s7]
                  · apply box_matrix_test 2 3 32 <;> norm_num <;> linarith only [s1,s4]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell184)) (by norm_num)
                  · apply box_matrix_test 118 119 256 <;> norm_num <;> linarith only [s3,s6]
                  · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s7,s5]
                  · apply box_matrix_test 2 3 32 <;> norm_num <;> linarith only [s1,s4]
              · rcases le_total h (85/128 : ℝ) with s7|s7
                · rcases le_total k (5/64 : ℝ) with s8|s8
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell185)) (by norm_num)
                    · apply box_matrix_test 119 120 256 <;> norm_num <;> linarith only [s6,b]
                    · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [s0,s7]
                    · apply box_matrix_test 4 5 64 <;> norm_num <;> linarith only [s1,s8]
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell186)) (by norm_num)
                    · apply box_matrix_test 119 120 256 <;> norm_num <;> linarith only [s6,b]
                    · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [s0,s7]
                    · apply box_matrix_test 5 6 64 <;> norm_num <;> linarith only [s8,s4]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell187)) (by norm_num)
                  · apply box_matrix_test 119 120 256 <;> norm_num <;> linarith only [s6,b]
                  · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s7,s5]
                  · apply box_matrix_test 2 3 32 <;> norm_num <;> linarith only [s1,s4]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell188)) (by norm_num)
              · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s3,b]
              · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s5,e]
              · apply box_matrix_test 2 3 32 <;> norm_num <;> linarith only [s1,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell189)) (by norm_num)
            · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s3,b]
            · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
            · apply box_matrix_test 3 4 32 <;> norm_num <;> linarith only [s4,g]

#print axioms thirdCell67
#print axioms thirdCell68
#print axioms thirdCell69
#print axioms thirdCell70
#print axioms thirdCell71
#print axioms thirdCell72
#print axioms thirdCell73
#print axioms thirdCell74
#print axioms thirdCell75
#print axioms thirdCell76
#print axioms thirdCell77
#print axioms thirdCell78
#print axioms thirdCell79
#print axioms thirdCell80
#print axioms thirdCell81
#print axioms thirdCell82
#print axioms thirdCell83
#print axioms thirdCell84
#print axioms thirdCell85
#print axioms thirdCell86
#print axioms thirdCell181
#print axioms thirdCell182
#print axioms thirdCell183
#print axioms thirdCell184
#print axioms thirdCell185
#print axioms thirdCell186
#print axioms thirdCell187
#print axioms thirdCell188
#print axioms thirdCell189
#print axioms ThirdPart16Proof

end
end MaisO51
