import MaisO51.NaturalBoxes
import MaisO51.ThirdPart21
import MaisO51.ThirdPart22

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell236 : natBoxCheck thirdTensor (boxMatrix 8 9 16) (boxMatrix 4 5 8) (boxMatrix 2 3 8) = true := by
  decide +kernel

theorem thirdCell237 : natBoxCheck thirdTensor (boxMatrix 9 10 16) (boxMatrix 4 5 8) (boxMatrix 2 3 8) = true := by
  decide +kernel

theorem thirdCell238 : natBoxCheck thirdTensor (boxMatrix 4 5 8) (boxMatrix 4 5 8) (boxMatrix 3 4 8) = true := by
  decide +kernel

theorem thirdCell239 : natBoxCheck thirdTensor (boxMatrix 5 6 8) (boxMatrix 4 5 8) (boxMatrix 2 3 8) = true := by
  decide +kernel

theorem thirdCell240 : natBoxCheck thirdTensor (boxMatrix 5 6 8) (boxMatrix 8 9 16) (boxMatrix 3 4 8) = true := by
  decide +kernel

theorem thirdCell241 : natBoxCheck thirdTensor (boxMatrix 5 6 8) (boxMatrix 9 10 16) (boxMatrix 3 4 8) = true := by
  decide +kernel

theorem thirdCell242 : natBoxCheck thirdTensor (boxMatrix 8 9 16) (boxMatrix 5 6 8) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem thirdCell243 : natBoxCheck thirdTensor (boxMatrix 9 10 16) (boxMatrix 5 6 8) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem thirdCell244 : natBoxCheck thirdTensor (boxMatrix 5 6 8) (boxMatrix 5 6 8) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem thirdCell245 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 3 4 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell246 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 2 3 4) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem thirdCell261 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 3 4 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem ThirdPart23Proof {d h k : ℝ}
    (h0 : d ∈ Icc (1/2 : ℝ) (2/2))
    (h1 : h ∈ Icc (1/2 : ℝ) (2/2))
    (h2 : k ∈ Icc (0/2 : ℝ) (1/2)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total d (3/4 : ℝ) with s0|s0
  · rcases le_total h (3/4 : ℝ) with s1|s1
    · rcases le_total k (1/4 : ℝ) with s2|s2
      · exact ThirdPart21Proof ⟨by linarith only [a],by linarith only [s0]⟩ ⟨by linarith only [c],by linarith only [s1]⟩ ⟨by linarith only [f],by linarith only [s2]⟩
      · rcases le_total h (5/8 : ℝ) with s3|s3
        · rcases le_total d (5/8 : ℝ) with s4|s4
          · rcases le_total k (3/8 : ℝ) with s5|s5
            · rcases le_total d (9/16 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell236)) (by norm_num)
                · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [a,s6]
                · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s3]
                · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [s2,s5]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell237)) (by norm_num)
                · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s6,s4]
                · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s3]
                · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [s2,s5]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell238)) (by norm_num)
              · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s3]
              · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s5,g]
          · rcases le_total k (3/8 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell239)) (by norm_num)
              · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s4,s0]
              · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s3]
              · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [s2,s5]
            · rcases le_total h (9/16 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell240)) (by norm_num)
                · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s4,s0]
                · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [c,s6]
                · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s5,g]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell241)) (by norm_num)
                · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s4,s0]
                · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s6,s3]
                · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s5,g]
        · rcases le_total d (5/8 : ℝ) with s4|s4
          · rcases le_total d (9/16 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell242)) (by norm_num)
              · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s3,s1]
              · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s2,g]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell243)) (by norm_num)
              · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s5,s4]
              · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s3,s1]
              · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s2,g]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell244)) (by norm_num)
            · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s4,s0]
            · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s3,s1]
            · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s2,g]
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell245)) (by norm_num)
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s0]
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s1,e]
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,g]
  · rcases le_total h (3/4 : ℝ) with s1|s1
    · rcases le_total k (1/4 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell246)) (by norm_num)
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,b]
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [c,s1]
        · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,s2]
      · exact ThirdPart22Proof ⟨by linarith only [s0],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [s1]⟩ ⟨by linarith only [s2],by linarith only [g]⟩
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell261)) (by norm_num)
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,b]
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s1,e]
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,g]

#print axioms thirdCell236
#print axioms thirdCell237
#print axioms thirdCell238
#print axioms thirdCell239
#print axioms thirdCell240
#print axioms thirdCell241
#print axioms thirdCell242
#print axioms thirdCell243
#print axioms thirdCell244
#print axioms thirdCell245
#print axioms thirdCell246
#print axioms thirdCell261
#print axioms ThirdPart23Proof

end
end MaisO51
