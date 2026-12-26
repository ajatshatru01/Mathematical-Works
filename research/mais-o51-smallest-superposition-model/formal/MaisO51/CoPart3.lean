import MaisO51.CoTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell53 : natBoxCheck coTensor (boxMatrix 48 49 64) (boxMatrix 54 55 64) (boxMatrix 31 32 32) = true := by
  decide +kernel

theorem coCell54 : natBoxCheck coTensor (boxMatrix 98 99 128) (boxMatrix 54 55 64) (boxMatrix 31 32 32) = true := by
  decide +kernel

theorem coCell55 : natBoxCheck coTensor (boxMatrix 99 100 128) (boxMatrix 54 55 64) (boxMatrix 31 32 32) = true := by
  decide +kernel

theorem coCell56 : natBoxCheck coTensor (boxMatrix 48 49 64) (boxMatrix 55 56 64) (boxMatrix 62 63 64) = true := by
  decide +kernel

theorem coCell57 : natBoxCheck coTensor (boxMatrix 48 49 64) (boxMatrix 55 56 64) (boxMatrix 63 64 64) = true := by
  decide +kernel

theorem coCell58 : natBoxCheck coTensor (boxMatrix 98 99 128) (boxMatrix 110 111 128) (boxMatrix 124 125 128) = true := by
  decide +kernel

theorem coCell59 : natBoxCheck coTensor (boxMatrix 98 99 128) (boxMatrix 110 111 128) (boxMatrix 125 126 128) = true := by
  decide +kernel

theorem coCell60 : natBoxCheck coTensor (boxMatrix 99 100 128) (boxMatrix 220 221 256) (boxMatrix 125 126 128) = true := by
  decide +kernel

theorem coCell61 : natBoxCheck coTensor (boxMatrix 99 100 128) (boxMatrix 221 222 256) (boxMatrix 62 63 64) = true := by
  decide +kernel

theorem coCell62 : natBoxCheck coTensor (boxMatrix 49 50 64) (boxMatrix 111 112 128) (boxMatrix 62 63 64) = true := by
  decide +kernel

theorem coCell63 : natBoxCheck coTensor (boxMatrix 49 50 64) (boxMatrix 55 56 64) (boxMatrix 63 64 64) = true := by
  decide +kernel

theorem CoPart3Proof {d h k : ℝ}
    (h0 : d ∈ Icc (24/32 : ℝ) (25/32))
    (h1 : h ∈ Icc (27/32 : ℝ) (28/32))
    (h2 : k ∈ Icc (31/32 : ℝ) (32/32)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (55/64 : ℝ) with s0|s0
  · rcases le_total d (49/64 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell53)) (by norm_num)
      · apply box_matrix_test 48 49 64 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [f,g]
    · rcases le_total d (99/128 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell54)) (by norm_num)
        · apply box_matrix_test 98 99 128 <;> norm_num <;> linarith only [s1,s2]
        · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [f,g]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell55)) (by norm_num)
        · apply box_matrix_test 99 100 128 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [f,g]
  · rcases le_total d (49/64 : ℝ) with s1|s1
    · rcases le_total k (63/64 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell56)) (by norm_num)
        · apply box_matrix_test 48 49 64 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [f,s2]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell57)) (by norm_num)
        · apply box_matrix_test 48 49 64 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 63 64 64 <;> norm_num <;> linarith only [s2,g]
    · rcases le_total k (63/64 : ℝ) with s2|s2
      · rcases le_total h (111/128 : ℝ) with s3|s3
        · rcases le_total d (99/128 : ℝ) with s4|s4
          · rcases le_total k (125/128 : ℝ) with s5|s5
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell58)) (by norm_num)
              · apply box_matrix_test 98 99 128 <;> norm_num <;> linarith only [s1,s4]
              · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s3]
              · apply box_matrix_test 124 125 128 <;> norm_num <;> linarith only [f,s5]
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell59)) (by norm_num)
              · apply box_matrix_test 98 99 128 <;> norm_num <;> linarith only [s1,s4]
              · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s3]
              · apply box_matrix_test 125 126 128 <;> norm_num <;> linarith only [s5,s2]
          · rcases le_total h (221/256 : ℝ) with s5|s5
            · rcases le_total k (125/128 : ℝ) with s6|s6
              · right
                exact ⟨⟨by linarith only [s4],by linarith only [b]⟩,
                  ⟨by linarith only [s0],by linarith only [s5]⟩,⟨by linarith only [f],by linarith only [s6]⟩⟩
              · left
                unfold coCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell60)) (by norm_num)
                · apply box_matrix_test 99 100 128 <;> norm_num <;> linarith only [s4,b]
                · apply box_matrix_test 220 221 256 <;> norm_num <;> linarith only [s0,s5]
                · apply box_matrix_test 125 126 128 <;> norm_num <;> linarith only [s6,s2]
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell61)) (by norm_num)
              · apply box_matrix_test 99 100 128 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 221 222 256 <;> norm_num <;> linarith only [s5,s3]
              · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [f,s2]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell62)) (by norm_num)
          · apply box_matrix_test 49 50 64 <;> norm_num <;> linarith only [s1,b]
          · apply box_matrix_test 111 112 128 <;> norm_num <;> linarith only [s3,e]
          · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [f,s2]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell63)) (by norm_num)
        · apply box_matrix_test 49 50 64 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 63 64 64 <;> norm_num <;> linarith only [s2,g]

#print axioms coCell53
#print axioms coCell54
#print axioms coCell55
#print axioms coCell56
#print axioms coCell57
#print axioms coCell58
#print axioms coCell59
#print axioms coCell60
#print axioms coCell61
#print axioms coCell62
#print axioms coCell63
#print axioms CoPart3Proof

end
end MaisO51
