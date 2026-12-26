import MaisO51.NaturalBoxes
import MaisO51.ThirdPart18

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell65 : natBoxCheck thirdTensor (boxMatrix 2 3 8) (boxMatrix 10 11 16) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem thirdCell208 : natBoxCheck thirdTensor (boxMatrix 3 4 8) (boxMatrix 10 11 16) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem thirdCell209 : natBoxCheck thirdTensor (boxMatrix 1 2 4) (boxMatrix 10 11 16) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem ThirdPart19Proof {d h k : ℝ}
    (h0 : d ∈ Icc (1/4 : ℝ) (2/4))
    (h1 : h ∈ Icc (10/16 : ℝ) (11/16))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (1/2 : ℝ) with s0|s0
  · rcases le_total d (3/8 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell65)) (by norm_num)
      · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [c,e]
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith only [f,s0]
    · rcases le_total k (1/4 : ℝ) with s2|s2
      · exact ThirdPart18Proof ⟨by linarith only [s1],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [e]⟩ ⟨by linarith only [f],by linarith only [s2]⟩
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell208)) (by norm_num)
        · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [s2,s0]
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell209)) (by norm_num)
    · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith only [c,e]
    · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell65
#print axioms thirdCell208
#print axioms thirdCell209
#print axioms ThirdPart19Proof

end
end MaisO51
