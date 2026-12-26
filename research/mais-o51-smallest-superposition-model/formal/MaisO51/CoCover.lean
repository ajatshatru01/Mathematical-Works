import MaisO51.CoTensor
import MaisO51.CoPart7

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell1 : natBoxCheck coTensor (boxMatrix 0 1 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coCell2 : natBoxCheck coTensor (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coCell3 : natBoxCheck coTensor (boxMatrix 0 1 4) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coCell4 : natBoxCheck coTensor (boxMatrix 1 2 4) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coCell5 : natBoxCheck coTensor (boxMatrix 1 2 2) (boxMatrix 1 2 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem CoCoverProof {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (1/2 : ℝ) with s0|s0
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell1)) (by norm_num)
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith only [f,g]
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell2)) (by norm_num)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,b]
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith only [f,g]
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · rcases le_total d (1/4 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell3)) (by norm_num)
        · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith only [f,g]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell4)) (by norm_num)
        · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s2,s1]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith only [f,g]
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell5)) (by norm_num)
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s2]
      · exact CoPart7Proof ⟨by linarith only [s1],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [e]⟩ ⟨by linarith only [s2],by linarith only [g]⟩

#print axioms coCell1
#print axioms coCell2
#print axioms coCell3
#print axioms coCell4
#print axioms coCell5
#print axioms CoCoverProof

end
end MaisO51
