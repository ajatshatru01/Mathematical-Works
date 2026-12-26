import MaisO51.NaturalBoxes
import MaisO51.ThirdPart2

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell18 : natBoxCheck thirdTensor (boxMatrix 30 31 32) (boxMatrix 30 31 64) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell19 : natBoxCheck thirdTensor (boxMatrix 31 32 32) (boxMatrix 60 61 128) (boxMatrix 120 121 256) = true := by
  decide +kernel

theorem thirdCell20 : natBoxCheck thirdTensor (boxMatrix 31 32 32) (boxMatrix 60 61 128) (boxMatrix 121 122 256) = true := by
  decide +kernel

theorem thirdCell21 : natBoxCheck thirdTensor (boxMatrix 62 63 64) (boxMatrix 61 62 128) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell22 : natBoxCheck thirdTensor (boxMatrix 126 127 128) (boxMatrix 122 123 256) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell23 : natBoxCheck thirdTensor (boxMatrix 127 128 128) (boxMatrix 244 245 512) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell24 : natBoxCheck thirdTensor (boxMatrix 127 128 128) (boxMatrix 245 246 512) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell25 : natBoxCheck thirdTensor (boxMatrix 63 64 64) (boxMatrix 123 124 256) (boxMatrix 60 61 128) = true := by
  decide +kernel

theorem thirdCell26 : natBoxCheck thirdTensor (boxMatrix 30 31 32) (boxMatrix 30 31 64) (boxMatrix 61 62 128) = true := by
  decide +kernel

theorem thirdCell44 : natBoxCheck thirdTensor (boxMatrix 15 16 16) (boxMatrix 30 31 64) (boxMatrix 31 32 64) = true := by
  decide +kernel

theorem ThirdPart3Proof {d h k : ℝ}
    (h0 : d ∈ Icc (15/16 : ℝ) (16/16))
    (h1 : h ∈ Icc (30/64 : ℝ) (31/64))
    (h2 : k ∈ Icc (15/32 : ℝ) (16/32)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (31/64 : ℝ) with s0|s0
  · rcases le_total k (61/128 : ℝ) with s1|s1
    · rcases le_total d (31/32 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell18)) (by norm_num)
        · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s1]
      · rcases le_total h (61/128 : ℝ) with s3|s3
        · rcases le_total k (121/256 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell19)) (by norm_num)
            · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [s2,b]
            · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [c,s3]
            · apply box_matrix_test 120 121 256 <;> norm_num <;> linarith only [f,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell20)) (by norm_num)
            · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [s2,b]
            · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [c,s3]
            · apply box_matrix_test 121 122 256 <;> norm_num <;> linarith only [s4,s1]
        · rcases le_total d (63/64 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell21)) (by norm_num)
            · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s1]
          · rcases le_total h (123/256 : ℝ) with s5|s5
            · rcases le_total d (127/128 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell22)) (by norm_num)
                · apply box_matrix_test 126 127 128 <;> norm_num <;> linarith only [s4,s6]
                · apply box_matrix_test 122 123 256 <;> norm_num <;> linarith only [s3,s5]
                · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s1]
              · rcases le_total h (245/512 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell23)) (by norm_num)
                  · apply box_matrix_test 127 128 128 <;> norm_num <;> linarith only [s6,b]
                  · apply box_matrix_test 244 245 512 <;> norm_num <;> linarith only [s3,s7]
                  · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s1]
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell24)) (by norm_num)
                  · apply box_matrix_test 127 128 128 <;> norm_num <;> linarith only [s6,b]
                  · apply box_matrix_test 245 246 512 <;> norm_num <;> linarith only [s7,s5]
                  · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s1]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell25)) (by norm_num)
              · apply box_matrix_test 63 64 64 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 123 124 256 <;> norm_num <;> linarith only [s5,e]
              · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (31/32 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell26)) (by norm_num)
        · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s1,s0]
      · exact ThirdPart2Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [e]⟩ ⟨by linarith only [s1],by linarith only [s0]⟩
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell44)) (by norm_num)
    · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 30 31 64 <;> norm_num <;> linarith only [c,e]
    · apply box_matrix_test 31 32 64 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell18
#print axioms thirdCell19
#print axioms thirdCell20
#print axioms thirdCell21
#print axioms thirdCell22
#print axioms thirdCell23
#print axioms thirdCell24
#print axioms thirdCell25
#print axioms thirdCell26
#print axioms thirdCell44
#print axioms ThirdPart3Proof

end
end MaisO51
