import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell190 : natBoxCheck thirdTensor (boxMatrix 15 16 32) (boxMatrix 20 21 32) (boxMatrix 0 1 16) = true := by
  decide +kernel

theorem thirdCell191 : natBoxCheck thirdTensor (boxMatrix 60 61 128) (boxMatrix 20 21 32) (boxMatrix 4 5 64) = true := by
  decide +kernel

theorem thirdCell192 : natBoxCheck thirdTensor (boxMatrix 60 61 128) (boxMatrix 20 21 32) (boxMatrix 5 6 64) = true := by
  decide +kernel

theorem thirdCell193 : natBoxCheck thirdTensor (boxMatrix 61 62 128) (boxMatrix 20 21 32) (boxMatrix 2 3 32) = true := by
  decide +kernel

theorem thirdCell194 : natBoxCheck thirdTensor (boxMatrix 60 61 128) (boxMatrix 20 21 32) (boxMatrix 3 4 32) = true := by
  decide +kernel

theorem thirdCell195 : natBoxCheck thirdTensor (boxMatrix 61 62 128) (boxMatrix 20 21 32) (boxMatrix 3 4 32) = true := by
  decide +kernel

theorem thirdCell196 : natBoxCheck thirdTensor (boxMatrix 31 32 64) (boxMatrix 20 21 32) (boxMatrix 1 2 16) = true := by
  decide +kernel

theorem thirdCell197 : natBoxCheck thirdTensor (boxMatrix 15 16 32) (boxMatrix 21 22 32) (boxMatrix 0 1 16) = true := by
  decide +kernel

theorem thirdCell198 : natBoxCheck thirdTensor (boxMatrix 30 31 64) (boxMatrix 21 22 32) (boxMatrix 4 5 64) = true := by
  decide +kernel

theorem thirdCell199 : natBoxCheck thirdTensor (boxMatrix 60 61 128) (boxMatrix 21 22 32) (boxMatrix 5 6 64) = true := by
  decide +kernel

theorem thirdCell200 : natBoxCheck thirdTensor (boxMatrix 61 62 128) (boxMatrix 21 22 32) (boxMatrix 5 6 64) = true := by
  decide +kernel

theorem thirdCell201 : natBoxCheck thirdTensor (boxMatrix 30 31 64) (boxMatrix 21 22 32) (boxMatrix 3 4 32) = true := by
  decide +kernel

theorem thirdCell202 : natBoxCheck thirdTensor (boxMatrix 31 32 64) (boxMatrix 21 22 32) (boxMatrix 1 2 16) = true := by
  decide +kernel

theorem ThirdPart17Proof {d h k : ℝ}
    (h0 : d ∈ Icc (15/32 : ℝ) (16/32))
    (h1 : h ∈ Icc (10/16 : ℝ) (11/16))
    (h2 : k ∈ Icc (0/8 : ℝ) (1/8)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (21/32 : ℝ) with s0|s0
  · rcases le_total k (1/16 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell190)) (by norm_num)
      · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 0 1 16 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (31/64 : ℝ) with s2|s2
      · rcases le_total k (3/32 : ℝ) with s3|s3
        · rcases le_total d (61/128 : ℝ) with s4|s4
          · rcases le_total k (5/64 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell191)) (by norm_num)
              · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 4 5 64 <;> norm_num <;> linarith only [s1,s5]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell192)) (by norm_num)
              · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 5 6 64 <;> norm_num <;> linarith only [s5,s3]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell193)) (by norm_num)
            · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 2 3 32 <;> norm_num <;> linarith only [s1,s3]
        · rcases le_total d (61/128 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell194)) (by norm_num)
            · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [a,s4]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 3 4 32 <;> norm_num <;> linarith only [s3,g]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell195)) (by norm_num)
            · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 3 4 32 <;> norm_num <;> linarith only [s3,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell196)) (by norm_num)
        · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 1 2 16 <;> norm_num <;> linarith only [s1,g]
  · rcases le_total k (1/16 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell197)) (by norm_num)
      · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 0 1 16 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (31/64 : ℝ) with s2|s2
      · rcases le_total k (3/32 : ℝ) with s3|s3
        · rcases le_total k (5/64 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell198)) (by norm_num)
            · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
            · apply box_matrix_test 4 5 64 <;> norm_num <;> linarith only [s1,s4]
          · rcases le_total d (61/128 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell199)) (by norm_num)
              · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
              · apply box_matrix_test 5 6 64 <;> norm_num <;> linarith only [s4,s3]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell200)) (by norm_num)
              · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s5,s2]
              · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
              · apply box_matrix_test 5 6 64 <;> norm_num <;> linarith only [s4,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell201)) (by norm_num)
          · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 3 4 32 <;> norm_num <;> linarith only [s3,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell202)) (by norm_num)
        · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 1 2 16 <;> norm_num <;> linarith only [s1,g]

#print axioms thirdCell190
#print axioms thirdCell191
#print axioms thirdCell192
#print axioms thirdCell193
#print axioms thirdCell194
#print axioms thirdCell195
#print axioms thirdCell196
#print axioms thirdCell197
#print axioms thirdCell198
#print axioms thirdCell199
#print axioms thirdCell200
#print axioms thirdCell201
#print axioms thirdCell202
#print axioms ThirdPart17Proof

end
end MaisO51
