import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell223 : natBoxCheck thirdTensor (boxMatrix 8 9 16) (boxMatrix 4 5 8) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell224 : natBoxCheck thirdTensor (boxMatrix 8 9 16) (boxMatrix 4 5 8) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell225 : natBoxCheck thirdTensor (boxMatrix 9 10 16) (boxMatrix 4 5 8) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem thirdCell226 : natBoxCheck thirdTensor (boxMatrix 5 6 8) (boxMatrix 4 5 8) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem thirdCell227 : natBoxCheck thirdTensor (boxMatrix 4 5 8) (boxMatrix 5 6 8) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell228 : natBoxCheck thirdTensor (boxMatrix 16 17 32) (boxMatrix 10 11 16) (boxMatrix 2 3 16) = true := by
  decide +kernel

theorem thirdCell229 : natBoxCheck thirdTensor (boxMatrix 17 18 32) (boxMatrix 10 11 16) (boxMatrix 2 3 16) = true := by
  decide +kernel

theorem thirdCell230 : natBoxCheck thirdTensor (boxMatrix 8 9 16) (boxMatrix 11 12 16) (boxMatrix 2 3 16) = true := by
  decide +kernel

theorem thirdCell231 : natBoxCheck thirdTensor (boxMatrix 16 17 32) (boxMatrix 10 11 16) (boxMatrix 3 4 16) = true := by
  decide +kernel

theorem thirdCell232 : natBoxCheck thirdTensor (boxMatrix 17 18 32) (boxMatrix 10 11 16) (boxMatrix 3 4 16) = true := by
  decide +kernel

theorem thirdCell233 : natBoxCheck thirdTensor (boxMatrix 8 9 16) (boxMatrix 11 12 16) (boxMatrix 3 4 16) = true := by
  decide +kernel

theorem thirdCell234 : natBoxCheck thirdTensor (boxMatrix 9 10 16) (boxMatrix 5 6 8) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell235 : natBoxCheck thirdTensor (boxMatrix 5 6 8) (boxMatrix 5 6 8) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem ThirdPart21Proof {d h k : ℝ}
    (h0 : d ∈ Icc (2/4 : ℝ) (3/4))
    (h1 : h ∈ Icc (2/4 : ℝ) (3/4))
    (h2 : k ∈ Icc (0/4 : ℝ) (1/4)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (5/8 : ℝ) with s0|s0
  · rcases le_total d (5/8 : ℝ) with s1|s1
    · rcases le_total d (9/16 : ℝ) with s2|s2
      · rcases le_total k (1/8 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell223)) (by norm_num)
          · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s0]
          · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell224)) (by norm_num)
          · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s0]
          · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s3,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell225)) (by norm_num)
        · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s2,s1]
        · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,g]
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell226)) (by norm_num)
      · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s1,b]
      · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,g]
  · rcases le_total d (5/8 : ℝ) with s1|s1
    · rcases le_total k (1/8 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell227)) (by norm_num)
        · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s2]
      · rcases le_total d (9/16 : ℝ) with s3|s3
        · rcases le_total k (3/16 : ℝ) with s4|s4
          · rcases le_total h (11/16 : ℝ) with s5|s5
            · rcases le_total d (17/32 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell228)) (by norm_num)
                · apply box_matrix_test 16 17 32 <;> norm_num <;> linarith only [a,s6]
                · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [s0,s5]
                · apply box_matrix_test 2 3 16 <;> norm_num <;> linarith only [s2,s4]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell229)) (by norm_num)
                · apply box_matrix_test 17 18 32 <;> norm_num <;> linarith only [s6,s3]
                · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [s0,s5]
                · apply box_matrix_test 2 3 16 <;> norm_num <;> linarith only [s2,s4]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell230)) (by norm_num)
              · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [a,s3]
              · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s5,e]
              · apply box_matrix_test 2 3 16 <;> norm_num <;> linarith only [s2,s4]
          · rcases le_total h (11/16 : ℝ) with s5|s5
            · rcases le_total d (17/32 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell231)) (by norm_num)
                · apply box_matrix_test 16 17 32 <;> norm_num <;> linarith only [a,s6]
                · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [s0,s5]
                · apply box_matrix_test 3 4 16 <;> norm_num <;> linarith only [s4,g]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell232)) (by norm_num)
                · apply box_matrix_test 17 18 32 <;> norm_num <;> linarith only [s6,s3]
                · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [s0,s5]
                · apply box_matrix_test 3 4 16 <;> norm_num <;> linarith only [s4,g]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell233)) (by norm_num)
              · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [a,s3]
              · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s5,e]
              · apply box_matrix_test 3 4 16 <;> norm_num <;> linarith only [s4,g]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell234)) (by norm_num)
          · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s3,s1]
          · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s2,g]
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell235)) (by norm_num)
      · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s1,b]
      · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,g]

#print axioms thirdCell223
#print axioms thirdCell224
#print axioms thirdCell225
#print axioms thirdCell226
#print axioms thirdCell227
#print axioms thirdCell228
#print axioms thirdCell229
#print axioms thirdCell230
#print axioms thirdCell231
#print axioms thirdCell232
#print axioms thirdCell233
#print axioms thirdCell234
#print axioms thirdCell235
#print axioms ThirdPart21Proof

end
end MaisO51
