import MaisO51.CoTensor
import MaisO51.CoPart1
import MaisO51.CoPart2
import MaisO51.CoPart3

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell25 : natBoxCheck coTensor (boxMatrix 12 13 16) (boxMatrix 26 27 32) (boxMatrix 15 16 16) = true := by
  decide +kernel

theorem coCell64 : natBoxCheck coTensor (boxMatrix 25 26 32) (boxMatrix 54 55 64) (boxMatrix 31 32 32) = true := by
  decide +kernel

theorem coCell65 : natBoxCheck coTensor (boxMatrix 25 26 32) (boxMatrix 55 56 64) (boxMatrix 31 32 32) = true := by
  decide +kernel

theorem CoPart4Proof {d h k : ℝ}
    (h0 : d ∈ Icc (12/16 : ℝ) (13/16))
    (h1 : h ∈ Icc (13/16 : ℝ) (14/16))
    (h2 : k ∈ Icc (15/16 : ℝ) (16/16)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (27/32 : ℝ) with s0|s0
  · left
    unfold coCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell25)) (by norm_num)
    · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith only [c,s0]
    · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith only [f,g]
  · rcases le_total k (31/32 : ℝ) with s1|s1
    · rcases le_total d (25/32 : ℝ) with s2|s2
      · exact CoPart1Proof ⟨by linarith only [a],by linarith only [s2]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
      · exact CoPart2Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
    · rcases le_total d (25/32 : ℝ) with s2|s2
      · exact CoPart3Proof ⟨by linarith only [a],by linarith only [s2]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [s1],by linarith only [g]⟩
      · rcases le_total h (55/64 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell64)) (by norm_num)
          · apply box_matrix_test 25 26 32 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [s0,s3]
          · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [s1,g]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell65)) (by norm_num)
          · apply box_matrix_test 25 26 32 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s3,e]
          · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [s1,g]

#print axioms coCell25
#print axioms coCell64
#print axioms coCell65
#print axioms CoPart4Proof

end
end MaisO51
