import MaisO51.NaturalBoxes
import MaisO51.ThirdPart19

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell58 : natBoxCheck thirdTensor (boxMatrix 2 3 8) (boxMatrix 4 5 8) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell59 : natBoxCheck thirdTensor (boxMatrix 6 7 16) (boxMatrix 4 5 8) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem thirdCell60 : natBoxCheck thirdTensor (boxMatrix 14 15 32) (boxMatrix 4 5 8) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell61 : natBoxCheck thirdTensor (boxMatrix 15 16 32) (boxMatrix 4 5 8) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell62 : natBoxCheck thirdTensor (boxMatrix 7 8 16) (boxMatrix 4 5 8) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell63 : natBoxCheck thirdTensor (boxMatrix 3 4 8) (boxMatrix 4 5 8) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem thirdCell64 : natBoxCheck thirdTensor (boxMatrix 1 2 4) (boxMatrix 4 5 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell210 : natBoxCheck thirdTensor (boxMatrix 2 3 8) (boxMatrix 11 12 16) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell211 : natBoxCheck thirdTensor (boxMatrix 6 7 16) (boxMatrix 11 12 16) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell212 : natBoxCheck thirdTensor (boxMatrix 28 29 64) (boxMatrix 11 12 16) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell213 : natBoxCheck thirdTensor (boxMatrix 29 30 64) (boxMatrix 11 12 16) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell214 : natBoxCheck thirdTensor (boxMatrix 14 15 32) (boxMatrix 11 12 16) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell215 : natBoxCheck thirdTensor (boxMatrix 15 16 32) (boxMatrix 11 12 16) (boxMatrix 0 1 8) = true := by
  decide +kernel

theorem thirdCell216 : natBoxCheck thirdTensor (boxMatrix 15 16 32) (boxMatrix 11 12 16) (boxMatrix 1 2 8) = true := by
  decide +kernel

theorem thirdCell217 : natBoxCheck thirdTensor (boxMatrix 7 8 16) (boxMatrix 11 12 16) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem thirdCell218 : natBoxCheck thirdTensor (boxMatrix 1 2 4) (boxMatrix 11 12 16) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem thirdCell219 : natBoxCheck thirdTensor (boxMatrix 2 3 8) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem thirdCell220 : natBoxCheck thirdTensor (boxMatrix 6 7 16) (boxMatrix 3 4 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell221 : natBoxCheck thirdTensor (boxMatrix 7 8 16) (boxMatrix 3 4 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell222 : natBoxCheck thirdTensor (boxMatrix 3 4 8) (boxMatrix 3 4 4) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem ThirdPart20Proof {d h k : ℝ}
    (h0 : d ∈ Icc (1/4 : ℝ) (2/4))
    (h1 : h ∈ Icc (1/2 : ℝ) (2/2))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (3/4 : ℝ) with s0|s0
  · rcases le_total h (5/8 : ℝ) with s1|s1
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · rcases le_total d (3/8 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell58)) (by norm_num)
          · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [a,s3]
          · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
          · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s2]
        · rcases le_total k (1/4 : ℝ) with s4|s4
          · rcases le_total d (7/16 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell59)) (by norm_num)
              · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [s3,s5]
              · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
              · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [f,s4]
            · rcases le_total k (1/8 : ℝ) with s6|s6
              · rcases le_total d (15/32 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell60)) (by norm_num)
                  · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [s5,s7]
                  · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
                  · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s6]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell61)) (by norm_num)
                  · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s7,b]
                  · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
                  · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s6]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell62)) (by norm_num)
                · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
                · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s6,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell63)) (by norm_num)
            · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s3,b]
            · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
            · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s4,s2]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell64)) (by norm_num)
        · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [a,b]
        · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith only [c,s1]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s2,g]
    · rcases le_total h (11/16 : ℝ) with s2|s2
      · exact ThirdPart19Proof ⟨by linarith only [a],by linarith only [b]⟩ ⟨by linarith only [s1],by linarith only [s2]⟩ ⟨by linarith only [f],by linarith only [g]⟩
      · rcases le_total k (1/2 : ℝ) with s3|s3
        · rcases le_total d (3/8 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell210)) (by norm_num)
            · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [a,s4]
            · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
            · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s3]
          · rcases le_total d (7/16 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell211)) (by norm_num)
              · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [s4,s5]
              · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
              · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s3]
            · rcases le_total k (1/4 : ℝ) with s6|s6
              · rcases le_total d (15/32 : ℝ) with s7|s7
                · rcases le_total k (1/8 : ℝ) with s8|s8
                  · rcases le_total d (29/64 : ℝ) with s9|s9
                    · left
                      unfold thirdCommon
                      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell212)) (by norm_num)
                      · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith only [s5,s9]
                      · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
                      · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s8]
                    · left
                      unfold thirdCommon
                      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell213)) (by norm_num)
                      · apply box_matrix_test 29 30 64 <;> norm_num <;> linarith only [s9,s7]
                      · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
                      · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s8]
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell214)) (by norm_num)
                    · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith only [s5,s7]
                    · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
                    · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s8,s6]
                · rcases le_total k (1/8 : ℝ) with s8|s8
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell215)) (by norm_num)
                    · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s7,b]
                    · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
                    · apply box_matrix_test 0 1 8 <;> norm_num <;> linarith only [f,s8]
                  · left
                    unfold thirdCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell216)) (by norm_num)
                    · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith only [s7,b]
                    · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
                    · apply box_matrix_test 1 2 8 <;> norm_num <;> linarith only [s8,s6]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell217)) (by norm_num)
                · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
                · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s6,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell218)) (by norm_num)
          · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [a,b]
          · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith only [s2,s0]
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s3,g]
  · rcases le_total d (3/8 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell219)) (by norm_num)
      · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith only [f,g]
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · rcases le_total d (7/16 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell220)) (by norm_num)
          · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith only [s1,s3]
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s2]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell221)) (by norm_num)
          · apply box_matrix_test 7 8 16 <;> norm_num <;> linarith only [s3,b]
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s2]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell222)) (by norm_num)
        · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s2,g]

#print axioms thirdCell58
#print axioms thirdCell59
#print axioms thirdCell60
#print axioms thirdCell61
#print axioms thirdCell62
#print axioms thirdCell63
#print axioms thirdCell64
#print axioms thirdCell210
#print axioms thirdCell211
#print axioms thirdCell212
#print axioms thirdCell213
#print axioms thirdCell214
#print axioms thirdCell215
#print axioms thirdCell216
#print axioms thirdCell217
#print axioms thirdCell218
#print axioms thirdCell219
#print axioms thirdCell220
#print axioms thirdCell221
#print axioms thirdCell222
#print axioms ThirdPart20Proof

end
end MaisO51
