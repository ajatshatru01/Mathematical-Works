import MaisO51.CoTensor
import MaisO51.CoPart4

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell19 : natBoxCheck coTensor (boxMatrix 6 7 8) (boxMatrix 12 13 16) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell20 : natBoxCheck coTensor (boxMatrix 12 13 16) (boxMatrix 26 27 32) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell21 : natBoxCheck coTensor (boxMatrix 12 13 16) (boxMatrix 27 28 32) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell22 : natBoxCheck coTensor (boxMatrix 13 14 16) (boxMatrix 26 27 32) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell23 : natBoxCheck coTensor (boxMatrix 13 14 16) (boxMatrix 27 28 32) (boxMatrix 14 15 16) = true := by
  decide +kernel

theorem coCell24 : natBoxCheck coTensor (boxMatrix 6 7 8) (boxMatrix 12 13 16) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell66 : natBoxCheck coTensor (boxMatrix 13 14 16) (boxMatrix 26 27 32) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell67 : natBoxCheck coTensor (boxMatrix 13 14 16) (boxMatrix 27 28 32) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem CoPart5Proof {d h k : ℝ}
    (h0 : d ∈ Icc (6/8 : ℝ) (7/8))
    (h1 : h ∈ Icc (6/8 : ℝ) (7/8))
    (h2 : k ∈ Icc (7/8 : ℝ) (8/8)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (15/16 : ℝ) with s0|s0
  · rcases le_total h (13/16 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell19)) (by norm_num)
      · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [c,s1]
      · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [f,s0]
    · rcases le_total d (13/16 : ℝ) with s2|s2
      · rcases le_total h (27/32 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell20)) (by norm_num)
          · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith only [s1,s3]
          · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [f,s0]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell21)) (by norm_num)
          · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 27 28 32 <;> norm_num <;> linarith only [s3,e]
          · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [f,s0]
      · rcases le_total h (27/32 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell22)) (by norm_num)
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith only [s1,s3]
          · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [f,s0]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell23)) (by norm_num)
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 27 28 32 <;> norm_num <;> linarith only [s3,e]
          · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith only [f,s0]
  · rcases le_total h (13/16 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell24)) (by norm_num)
      · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [c,s1]
      · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s0,g]
    · rcases le_total d (13/16 : ℝ) with s2|s2
      · exact CoPart4Proof ⟨by linarith only [a],by linarith only [s2]⟩ ⟨by linarith only [s1],by linarith only [e]⟩ ⟨by linarith only [s0],by linarith only [g]⟩
      · rcases le_total h (27/32 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell66)) (by norm_num)
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith only [s1,s3]
          · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s0,g]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell67)) (by norm_num)
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 27 28 32 <;> norm_num <;> linarith only [s3,e]
          · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [s0,g]

#print axioms coCell19
#print axioms coCell20
#print axioms coCell21
#print axioms coCell22
#print axioms coCell23
#print axioms coCell24
#print axioms coCell66
#print axioms coCell67
#print axioms CoPart5Proof

end
end MaisO51
