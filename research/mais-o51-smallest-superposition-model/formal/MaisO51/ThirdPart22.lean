import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell247 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 4 5 8) (boxMatrix 2 3 8) = true := by
  decide +kernel

theorem thirdCell248 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 8 9 16) (boxMatrix 6 7 16) = true := by
  decide +kernel

theorem thirdCell249 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 16 17 32) (boxMatrix 7 8 16) = true := by
  decide +kernel

theorem thirdCell250 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 17 18 32) (boxMatrix 7 8 16) = true := by
  decide +kernel

theorem thirdCell251 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 9 10 16) (boxMatrix 3 4 8) = true := by
  decide +kernel

theorem thirdCell252 : natBoxCheck thirdTensor (boxMatrix 7 8 8) (boxMatrix 4 5 8) (boxMatrix 6 7 16) = true := by
  decide +kernel

theorem thirdCell253 : natBoxCheck thirdTensor (boxMatrix 14 15 16) (boxMatrix 8 9 16) (boxMatrix 14 15 32) = true := by
  decide +kernel

theorem thirdCell254 : natBoxCheck thirdTensor (boxMatrix 14 15 16) (boxMatrix 16 17 32) (boxMatrix 15 16 32) = true := by
  decide +kernel

theorem thirdCell255 : natBoxCheck thirdTensor (boxMatrix 14 15 16) (boxMatrix 17 18 32) (boxMatrix 15 16 32) = true := by
  decide +kernel

theorem thirdCell256 : natBoxCheck thirdTensor (boxMatrix 15 16 16) (boxMatrix 8 9 16) (boxMatrix 14 15 32) = true := by
  decide +kernel

theorem thirdCell257 : natBoxCheck thirdTensor (boxMatrix 15 16 16) (boxMatrix 8 9 16) (boxMatrix 30 31 64) = true := by
  decide +kernel

theorem thirdCell258 : natBoxCheck thirdTensor (boxMatrix 15 16 16) (boxMatrix 8 9 16) (boxMatrix 31 32 64) = true := by
  decide +kernel

theorem thirdCell259 : natBoxCheck thirdTensor (boxMatrix 7 8 8) (boxMatrix 9 10 16) (boxMatrix 7 8 16) = true := by
  decide +kernel

theorem thirdCell260 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 5 6 8) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem ThirdPart22Proof {d h k : ℝ}
    (h0 : d ∈ Icc (3/4 : ℝ) (4/4))
    (h1 : h ∈ Icc (2/4 : ℝ) (3/4))
    (h2 : k ∈ Icc (1/4 : ℝ) (2/4)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (5/8 : ℝ) with s0|s0
  · rcases le_total k (3/8 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell247)) (by norm_num)
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (7/8 : ℝ) with s2|s2
      · rcases le_total h (9/16 : ℝ) with s3|s3
        · rcases le_total k (7/16 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell248)) (by norm_num)
            · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [c,s3]
            · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [s1,s4]
          · rcases le_total h (17/32 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell249)) (by norm_num)
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
              · apply box_matrix_test 16 17 32 <;> norm_num <;> linarith only [c,s5]
              · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s4,g]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell250)) (by norm_num)
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
              · apply box_matrix_test 17 18 32 <;> norm_num <;> linarith only [s5,s3]
              · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s4,g]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell251)) (by norm_num)
          · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s3,s0]
          · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total k (7/16 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell252)) (by norm_num)
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s0]
          · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [s1,s3]
        · rcases le_total h (9/16 : ℝ) with s4|s4
          · rcases le_total d (15/16 : ℝ) with s5|s5
            · rcases le_total k (15/32 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell253)) (by norm_num)
                · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [s2,s5]
                · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [c,s4]
                · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [s3,s6]
              · rcases le_total h (17/32 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell254)) (by norm_num)
                  · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [s2,s5]
                  · apply box_matrix_test 16 17 32 <;> norm_num <;> linarith only [c,s7]
                  · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s6,g]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell255)) (by norm_num)
                  · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [s2,s5]
                  · apply box_matrix_test 17 18 32 <;> norm_num <;> linarith only [s7,s4]
                  · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s6,g]
            · rcases le_total k (15/32 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell256)) (by norm_num)
                · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [c,s4]
                · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [s3,s6]
              · rcases le_total k (31/64 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell257)) (by norm_num)
                  · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s5,b]
                  · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [c,s4]
                  · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [s6,s7]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell258)) (by norm_num)
                  · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s5,b]
                  · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [c,s4]
                  · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s7,g]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell259)) (by norm_num)
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
            · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s4,s0]
            · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s3,g]
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell260)) (by norm_num)
    · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s0,e]
    · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [f,g]

#print axioms thirdCell247
#print axioms thirdCell248
#print axioms thirdCell249
#print axioms thirdCell250
#print axioms thirdCell251
#print axioms thirdCell252
#print axioms thirdCell253
#print axioms thirdCell254
#print axioms thirdCell255
#print axioms thirdCell256
#print axioms thirdCell257
#print axioms thirdCell258
#print axioms thirdCell259
#print axioms thirdCell260
#print axioms ThirdPart22Proof

end
end MaisO51
