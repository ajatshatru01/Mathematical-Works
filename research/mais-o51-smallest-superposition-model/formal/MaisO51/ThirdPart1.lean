import MaisO51.ThirdTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell29 : boxCheck thirdTensor (boxMatrix 126 127 128) (boxMatrix 122 123 256) (boxMatrix 122 123 256) = true := by
  decide +kernel

theorem thirdCell30 : boxCheck thirdTensor (boxMatrix 254 255 256) (boxMatrix 244 245 512) (boxMatrix 488 489 1024) = true := by
  decide +kernel

theorem thirdCell31 : boxCheck thirdTensor (boxMatrix 255 256 256) (boxMatrix 488 489 1024) (boxMatrix 488 489 1024) = true := by
  decide +kernel

theorem thirdCell32 : boxCheck thirdTensor (boxMatrix 255 256 256) (boxMatrix 489 490 1024) (boxMatrix 488 489 1024) = true := by
  decide +kernel

theorem thirdCell33 : boxCheck thirdTensor (boxMatrix 254 255 256) (boxMatrix 244 245 512) (boxMatrix 489 490 1024) = true := by
  decide +kernel

theorem thirdCell34 : boxCheck thirdTensor (boxMatrix 255 256 256) (boxMatrix 488 489 1024) (boxMatrix 489 490 1024) = true := by
  decide +kernel

theorem thirdCell35 : boxCheck thirdTensor (boxMatrix 255 256 256) (boxMatrix 489 490 1024) (boxMatrix 489 490 1024) = true := by
  decide +kernel

theorem thirdCell36 : boxCheck thirdTensor (boxMatrix 127 128 128) (boxMatrix 244 245 512) (boxMatrix 245 246 512) = true := by
  decide +kernel

theorem thirdCell37 : boxCheck thirdTensor (boxMatrix 254 255 256) (boxMatrix 245 246 512) (boxMatrix 244 245 512) = true := by
  decide +kernel

theorem thirdCell38 : boxCheck thirdTensor (boxMatrix 255 256 256) (boxMatrix 245 246 512) (boxMatrix 244 245 512) = true := by
  decide +kernel

theorem thirdCell39 : boxCheck thirdTensor (boxMatrix 127 128 128) (boxMatrix 245 246 512) (boxMatrix 245 246 512) = true := by
  decide +kernel

theorem thirdCell40 : boxCheck thirdTensor (boxMatrix 63 64 64) (boxMatrix 122 123 256) (boxMatrix 123 124 256) = true := by
  decide +kernel

theorem ThirdPart1Proof {d h k : ℝ}
    (h0 : d ∈ Icc (63/64 : ℝ) (64/64))
    (h1 : h ∈ Icc (122/256 : ℝ) (123/256))
    (h2 : k ∈ Icc (61/128 : ℝ) (62/128)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (123/256 : ℝ) with s0|s0
  · rcases le_total d (127/128 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ thirdCell29) (by norm_num)
      · apply box_matrix_test 126 127 128 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 122 123 256 <;> norm_num <;> linarith only [c,e]
      · apply box_matrix_test 122 123 256 <;> norm_num <;> linarith only [f,s0]
    · rcases le_total h (245/512 : ℝ) with s2|s2
      · rcases le_total k (245/512 : ℝ) with s3|s3
        · rcases le_total k (489/1024 : ℝ) with s4|s4
          · rcases le_total d (255/256 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ thirdCell30) (by norm_num)
              · apply box_matrix_test 254 255 256 <;> norm_num <;> linarith only [s1,s5]
              · apply box_matrix_test 244 245 512 <;> norm_num <;> linarith only [c,s2]
              · apply box_matrix_test 488 489 1024 <;> norm_num <;> linarith only [f,s4]
            · rcases le_total h (489/1024 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ thirdCell31) (by norm_num)
                · apply box_matrix_test 255 256 256 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 488 489 1024 <;> norm_num <;> linarith only [c,s6]
                · apply box_matrix_test 488 489 1024 <;> norm_num <;> linarith only [f,s4]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ thirdCell32) (by norm_num)
                · apply box_matrix_test 255 256 256 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 489 490 1024 <;> norm_num <;> linarith only [s6,s2]
                · apply box_matrix_test 488 489 1024 <;> norm_num <;> linarith only [f,s4]
          · rcases le_total d (255/256 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ thirdCell33) (by norm_num)
              · apply box_matrix_test 254 255 256 <;> norm_num <;> linarith only [s1,s5]
              · apply box_matrix_test 244 245 512 <;> norm_num <;> linarith only [c,s2]
              · apply box_matrix_test 489 490 1024 <;> norm_num <;> linarith only [s4,s3]
            · rcases le_total h (489/1024 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ thirdCell34) (by norm_num)
                · apply box_matrix_test 255 256 256 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 488 489 1024 <;> norm_num <;> linarith only [c,s6]
                · apply box_matrix_test 489 490 1024 <;> norm_num <;> linarith only [s4,s3]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ thirdCell35) (by norm_num)
                · apply box_matrix_test 255 256 256 <;> norm_num <;> linarith only [s5,b]
                · apply box_matrix_test 489 490 1024 <;> norm_num <;> linarith only [s6,s2]
                · apply box_matrix_test 489 490 1024 <;> norm_num <;> linarith only [s4,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ thirdCell36) (by norm_num)
          · apply box_matrix_test 127 128 128 <;> norm_num <;> linarith only [s1,b]
          · apply box_matrix_test 244 245 512 <;> norm_num <;> linarith only [c,s2]
          · apply box_matrix_test 245 246 512 <;> norm_num <;> linarith only [s3,s0]
      · rcases le_total k (245/512 : ℝ) with s3|s3
        · rcases le_total d (255/256 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ thirdCell37) (by norm_num)
            · apply box_matrix_test 254 255 256 <;> norm_num <;> linarith only [s1,s4]
            · apply box_matrix_test 245 246 512 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 244 245 512 <;> norm_num <;> linarith only [f,s3]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ thirdCell38) (by norm_num)
            · apply box_matrix_test 255 256 256 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 245 246 512 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 244 245 512 <;> norm_num <;> linarith only [f,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ thirdCell39) (by norm_num)
          · apply box_matrix_test 127 128 128 <;> norm_num <;> linarith only [s1,b]
          · apply box_matrix_test 245 246 512 <;> norm_num <;> linarith only [s2,e]
          · apply box_matrix_test 245 246 512 <;> norm_num <;> linarith only [s3,s0]
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ thirdCell40) (by norm_num)
    · apply box_matrix_test 63 64 64 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 122 123 256 <;> norm_num <;> linarith only [c,e]
    · apply box_matrix_test 123 124 256 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell29
#print axioms thirdCell30
#print axioms thirdCell31
#print axioms thirdCell32
#print axioms thirdCell33
#print axioms thirdCell34
#print axioms thirdCell35
#print axioms thirdCell36
#print axioms thirdCell37
#print axioms thirdCell38
#print axioms thirdCell39
#print axioms thirdCell40
#print axioms ThirdPart1Proof

end
end MaisO51
