import MaisO51.CoTensor
import MaisO51.CoPart5

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell17 : natBoxCheck coTensor (boxMatrix 6 7 8) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem coCell18 : natBoxCheck coTensor (boxMatrix 7 8 8) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem coCell68 : natBoxCheck coTensor (boxMatrix 7 8 8) (boxMatrix 12 13 16) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem coCell69 : natBoxCheck coTensor (boxMatrix 7 8 8) (boxMatrix 13 14 16) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem coCell70 : natBoxCheck coTensor (boxMatrix 3 4 4) (boxMatrix 7 8 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem coCell71 : natBoxCheck coTensor (boxMatrix 6 7 8) (boxMatrix 7 8 8) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell72 : natBoxCheck coTensor (boxMatrix 12 13 16) (boxMatrix 7 8 8) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell73 : natBoxCheck coTensor (boxMatrix 13 14 16) (boxMatrix 7 8 8) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell74 : natBoxCheck coTensor (boxMatrix 7 8 8) (boxMatrix 7 8 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem CoPart6Proof {d h k : ℝ}
    (h0 : d ∈ Icc (3/4 : ℝ) (4/4))
    (h1 : h ∈ Icc (3/4 : ℝ) (4/4))
    (h2 : k ∈ Icc (3/4 : ℝ) (4/4)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (7/8 : ℝ) with s0|s0
  · rcases le_total k (7/8 : ℝ) with s1|s1
    · rcases le_total d (7/8 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell17)) (by norm_num)
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [f,s1]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell18)) (by norm_num)
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (7/8 : ℝ) with s2|s2
      · exact CoPart5Proof ⟨by linarith only [a],by linarith only [s2]⟩ ⟨by linarith only [c],by linarith only [s0]⟩ ⟨by linarith only [s1],by linarith only [g]⟩
      · rcases le_total h (13/16 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell68)) (by norm_num)
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [c,s3]
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s1,g]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell69)) (by norm_num)
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s3,s0]
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s1,g]
  · rcases le_total k (7/8 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell70)) (by norm_num)
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (7/8 : ℝ) with s2|s2
      · rcases le_total k (15/16 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell71)) (by norm_num)
          · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [s1,s3]
        · rcases le_total d (13/16 : ℝ) with s4|s4
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell72)) (by norm_num)
            · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [a,s4]
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s0,e]
            · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s3,g]
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell73)) (by norm_num)
            · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s0,e]
            · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s3,g]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell74)) (by norm_num)
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith only [s1,g]

#print axioms coCell17
#print axioms coCell18
#print axioms coCell68
#print axioms coCell69
#print axioms coCell70
#print axioms coCell71
#print axioms coCell72
#print axioms coCell73
#print axioms coCell74
#print axioms CoPart6Proof

end
end MaisO51
