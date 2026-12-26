import MaisO51.CoTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell26 : natBoxCheck coTensor (boxMatrix 24 25 32) (boxMatrix 54 55 64) (boxMatrix 60 61 64) = true := by
  decide +kernel

theorem coCell27 : natBoxCheck coTensor (boxMatrix 48 49 64) (boxMatrix 54 55 64) (boxMatrix 61 62 64) = true := by
  decide +kernel

theorem coCell28 : natBoxCheck coTensor (boxMatrix 49 50 64) (boxMatrix 54 55 64) (boxMatrix 122 123 128) = true := by
  decide +kernel

theorem coCell29 : natBoxCheck coTensor (boxMatrix 49 50 64) (boxMatrix 54 55 64) (boxMatrix 246 247 256) = true := by
  decide +kernel

theorem coCell30 : natBoxCheck coTensor (boxMatrix 98 99 128) (boxMatrix 54 55 64) (boxMatrix 247 248 256) = true := by
  decide +kernel

theorem coCell31 : natBoxCheck coTensor (boxMatrix 99 100 128) (boxMatrix 54 55 64) (boxMatrix 247 248 256) = true := by
  decide +kernel

theorem coCell32 : natBoxCheck coTensor (boxMatrix 24 25 32) (boxMatrix 110 111 128) (boxMatrix 60 61 64) = true := by
  decide +kernel

theorem coCell33 : natBoxCheck coTensor (boxMatrix 48 49 64) (boxMatrix 110 111 128) (boxMatrix 61 62 64) = true := by
  decide +kernel

theorem coCell34 : natBoxCheck coTensor (boxMatrix 49 50 64) (boxMatrix 110 111 128) (boxMatrix 122 123 128) = true := by
  decide +kernel

theorem coCell35 : natBoxCheck coTensor (boxMatrix 98 99 128) (boxMatrix 110 111 128) (boxMatrix 123 124 128) = true := by
  decide +kernel

theorem coCell36 : natBoxCheck coTensor (boxMatrix 24 25 32) (boxMatrix 111 112 128) (boxMatrix 30 31 32) = true := by
  decide +kernel

theorem CoPart1Proof {d h k : ℝ}
    (h0 : d ∈ Icc (24/32 : ℝ) (25/32))
    (h1 : h ∈ Icc (27/32 : ℝ) (28/32))
    (h2 : k ∈ Icc (30/32 : ℝ) (31/32)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (55/64 : ℝ) with s0|s0
  · rcases le_total k (61/64 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell26)) (by norm_num)
      · apply box_matrix_test 24 25 32 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 60 61 64 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (49/64 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell27)) (by norm_num)
        · apply box_matrix_test 48 49 64 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 61 62 64 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total k (123/128 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell28)) (by norm_num)
          · apply box_matrix_test 49 50 64 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
          · apply box_matrix_test 122 123 128 <;> norm_num <;> linarith only [s1,s3]
        · rcases le_total k (247/256 : ℝ) with s4|s4
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell29)) (by norm_num)
            · apply box_matrix_test 49 50 64 <;> norm_num <;> linarith only [s2,b]
            · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 246 247 256 <;> norm_num <;> linarith only [s3,s4]
          · rcases le_total d (99/128 : ℝ) with s5|s5
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell30)) (by norm_num)
              · apply box_matrix_test 98 99 128 <;> norm_num <;> linarith only [s2,s5]
              · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 247 248 256 <;> norm_num <;> linarith only [s4,g]
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell31)) (by norm_num)
              · apply box_matrix_test 99 100 128 <;> norm_num <;> linarith only [s5,b]
              · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 247 248 256 <;> norm_num <;> linarith only [s4,g]
  · rcases le_total h (111/128 : ℝ) with s1|s1
    · rcases le_total k (61/64 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell32)) (by norm_num)
        · apply box_matrix_test 24 25 32 <;> norm_num <;> linarith only [a,b]
        · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s1]
        · apply box_matrix_test 60 61 64 <;> norm_num <;> linarith only [f,s2]
      · rcases le_total d (49/64 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell33)) (by norm_num)
          · apply box_matrix_test 48 49 64 <;> norm_num <;> linarith only [a,s3]
          · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s1]
          · apply box_matrix_test 61 62 64 <;> norm_num <;> linarith only [s2,g]
        · rcases le_total k (123/128 : ℝ) with s4|s4
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell34)) (by norm_num)
            · apply box_matrix_test 49 50 64 <;> norm_num <;> linarith only [s3,b]
            · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s1]
            · apply box_matrix_test 122 123 128 <;> norm_num <;> linarith only [s2,s4]
          · rcases le_total d (99/128 : ℝ) with s5|s5
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell35)) (by norm_num)
              · apply box_matrix_test 98 99 128 <;> norm_num <;> linarith only [s3,s5]
              · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s1]
              · apply box_matrix_test 123 124 128 <;> norm_num <;> linarith only [s4,g]
            · right
              exact ⟨⟨by linarith only [s5],by linarith only [b]⟩,
                ⟨by linarith only [s0],by linarith only [s1]⟩,⟨by linarith only [s4],by linarith only [g]⟩⟩
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell36)) (by norm_num)
      · apply box_matrix_test 24 25 32 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 111 112 128 <;> norm_num <;> linarith only [s1,e]
      · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith only [f,g]

#print axioms coCell26
#print axioms coCell27
#print axioms coCell28
#print axioms coCell29
#print axioms coCell30
#print axioms coCell31
#print axioms coCell32
#print axioms coCell33
#print axioms coCell34
#print axioms coCell35
#print axioms coCell36
#print axioms CoPart1Proof

end
end MaisO51
