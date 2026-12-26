import MaisO51.CoTensor
import MaisO51.CoPart6

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell6 : natBoxCheck coTensor (boxMatrix 1 2 2) (boxMatrix 2 3 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem coCell7 : natBoxCheck coTensor (boxMatrix 1 2 2) (boxMatrix 2 3 4) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem coCell8 : natBoxCheck coTensor (boxMatrix 1 2 2) (boxMatrix 3 4 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem coCell9 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem coCell10 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 12 13 16) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem coCell11 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 13 14 16) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell12 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 26 27 32) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell13 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 54 55 64) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell14 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 55 56 64) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell15 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 7 8 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem coCell16 : natBoxCheck coTensor (boxMatrix 2 3 4) (boxMatrix 7 8 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem CoPart7Proof {d h k : ℝ}
    (h0 : d ∈ Icc (1/2 : ℝ) (2/2))
    (h1 : h ∈ Icc (1/2 : ℝ) (2/2))
    (h2 : k ∈ Icc (1/2 : ℝ) (2/2)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (3/4 : ℝ) with s0|s0
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell6)) (by norm_num)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [f,s1]
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell7)) (by norm_num)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s1,g]
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell8)) (by norm_num)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (3/4 : ℝ) with s2|s2
      · rcases le_total h (7/8 : ℝ) with s3|s3
        · rcases le_total k (7/8 : ℝ) with s4|s4
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell9)) (by norm_num)
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [s0,s3]
            · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [s1,s4]
          · rcases le_total h (13/16 : ℝ) with s5|s5
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell10)) (by norm_num)
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
              · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [s0,s5]
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s4,g]
            · rcases le_total k (15/16 : ℝ) with s6|s6
              · left
                unfold coCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell11)) (by norm_num)
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
                · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s5,s3]
                · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [s4,s6]
              · rcases le_total h (27/32 : ℝ) with s7|s7
                · left
                  unfold coCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell12)) (by norm_num)
                  · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
                  · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith only [s5,s7]
                  · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s6,g]
                · rcases le_total h (55/64 : ℝ) with s8|s8
                  · left
                    unfold coCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell13)) (by norm_num)
                    · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
                    · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [s7,s8]
                    · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s6,g]
                  · left
                    unfold coCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell14)) (by norm_num)
                    · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
                    · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s8,s3]
                    · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s6,g]
        · rcases le_total k (7/8 : ℝ) with s4|s4
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell15)) (by norm_num)
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [s1,s4]
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell16)) (by norm_num)
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s4,g]
      · exact CoPart6Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [s1],by linarith only [g]⟩

#print axioms coCell6
#print axioms coCell7
#print axioms coCell8
#print axioms coCell9
#print axioms coCell10
#print axioms coCell11
#print axioms coCell12
#print axioms coCell13
#print axioms coCell14
#print axioms coCell15
#print axioms coCell16
#print axioms CoPart7Proof

end
end MaisO51
