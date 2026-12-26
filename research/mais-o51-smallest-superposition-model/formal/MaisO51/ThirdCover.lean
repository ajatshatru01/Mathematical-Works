import MaisO51.NaturalBoxes
import MaisO51.ThirdPart7
import MaisO51.ThirdPart20
import MaisO51.ThirdPart23

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell1 : natBoxCheck thirdTensor (boxMatrix 0 1 2) (boxMatrix 0 1 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell52 : natBoxCheck thirdTensor (boxMatrix 0 1 2) (boxMatrix 0 1 2) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell53 : natBoxCheck thirdTensor (boxMatrix 1 2 2) (boxMatrix 0 1 4) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell54 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 1 2 4) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell55 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 2 3 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell56 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 3 4 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell57 : natBoxCheck thirdTensor (boxMatrix 0 1 4) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem thirdCell262 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 4 5 8) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem thirdCell263 : natBoxCheck thirdTensor (boxMatrix 6 7 8) (boxMatrix 8 9 16) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem thirdCell264 : natBoxCheck thirdTensor (boxMatrix 7 8 8) (boxMatrix 8 9 16) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem thirdCell265 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 9 10 16) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem thirdCell266 : natBoxCheck thirdTensor (boxMatrix 1 2 2) (boxMatrix 4 5 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem thirdCell267 : natBoxCheck thirdTensor (boxMatrix 2 3 4) (boxMatrix 5 6 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell268 : natBoxCheck thirdTensor (boxMatrix 3 4 4) (boxMatrix 5 6 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell269 : natBoxCheck thirdTensor (boxMatrix 1 2 2) (boxMatrix 3 4 4) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem ThirdCoverProof {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (1/2 : ℝ) with s0|s0
  · rcases le_total k (1/2 : ℝ) with s1|s1
    · rcases le_total d (1/2 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell1)) (by norm_num)
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s1]
      · exact ThirdPart7Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [s0]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
    · rcases le_total d (1/2 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell52)) (by norm_num)
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total h (1/4 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell53)) (by norm_num)
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [c,s3]
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,g]
        · rcases le_total d (3/4 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell54)) (by norm_num)
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s3,s0]
            · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,g]
          · rcases le_total h (3/8 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell55)) (by norm_num)
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [s3,s5]
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,g]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell56)) (by norm_num)
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s5,s0]
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,g]
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · rcases le_total d (1/4 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell57)) (by norm_num)
        · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith only [f,g]
      · exact ThirdPart20Proof ⟨by linarith only [s2],by linarith only [s1]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [g]⟩
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · exact ThirdPart23Proof ⟨by linarith only [s1],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s2]⟩
      · rcases le_total h (3/4 : ℝ) with s3|s3
        · rcases le_total h (5/8 : ℝ) with s4|s4
          · rcases le_total k (3/4 : ℝ) with s5|s5
            · rcases le_total d (3/4 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell262)) (by norm_num)
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s1,s6]
                · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [s0,s4]
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s2,s5]
              · rcases le_total h (9/16 : ℝ) with s7|s7
                · rcases le_total d (7/8 : ℝ) with s8|s8
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell263)) (by norm_num)
                    · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [s6,s8]
                    · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [s0,s7]
                    · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s2,s5]
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell264)) (by norm_num)
                    · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s8,b]
                    · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith only [s0,s7]
                    · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s2,s5]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell265)) (by norm_num)
                  · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s6,b]
                  · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith only [s7,s4]
                  · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s2,s5]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell266)) (by norm_num)
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,b]
              · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [s0,s4]
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s5,g]
          · rcases le_total d (3/4 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell267)) (by norm_num)
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [s1,s5]
              · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s4,s3]
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s2,g]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell268)) (by norm_num)
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s5,b]
              · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith only [s4,s3]
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s2,g]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell269)) (by norm_num)
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,b]
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s3,e]
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s2,g]

#print axioms thirdCell1
#print axioms thirdCell52
#print axioms thirdCell53
#print axioms thirdCell54
#print axioms thirdCell55
#print axioms thirdCell56
#print axioms thirdCell57
#print axioms thirdCell262
#print axioms thirdCell263
#print axioms thirdCell264
#print axioms thirdCell265
#print axioms thirdCell266
#print axioms thirdCell267
#print axioms thirdCell268
#print axioms thirdCell269
#print axioms ThirdCoverProof

end
end MaisO51
