import MaisO51.NaturalBoxes
import MaisO51.ThirdPart1

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell27 : natBoxCheck thirdTensor (boxMatrix 31 32 32) (boxMatrix 60 61 128) (boxMatrix 61 62 128) = true := by
  decide +kernel

theorem thirdCell28 : natBoxCheck thirdTensor (boxMatrix 62 63 64) (boxMatrix 61 62 128) (boxMatrix 61 62 128) = true := by
  decide +kernel

theorem thirdCell41 : natBoxCheck thirdTensor (boxMatrix 126 127 128) (boxMatrix 123 124 256) (boxMatrix 122 123 256) = true := by
  decide +kernel

theorem thirdCell42 : natBoxCheck thirdTensor (boxMatrix 127 128 128) (boxMatrix 123 124 256) (boxMatrix 122 123 256) = true := by
  decide +kernel

theorem thirdCell43 : natBoxCheck thirdTensor (boxMatrix 63 64 64) (boxMatrix 123 124 256) (boxMatrix 123 124 256) = true := by
  decide +kernel

theorem ThirdPart2Proof {d h k : ℝ}
    (h0 : d ∈ Icc (31/32 : ℝ) (32/32))
    (h1 : h ∈ Icc (30/64 : ℝ) (31/64))
    (h2 : k ∈ Icc (61/128 : ℝ) (62/128)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (61/128 : ℝ) with s0|s0
  · left
    unfold thirdCommon
    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell27)) (by norm_num)
    · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith only [a,b]
    · apply box_matrix_test 60 61 128 <;> norm_num <;> linarith only [c,s0]
    · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [f,g]
  · rcases le_total d (63/64 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell28)) (by norm_num)
      · apply box_matrix_test 62 63 64 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 61 62 128 <;> norm_num <;> linarith only [f,g]
    · rcases le_total h (123/256 : ℝ) with s2|s2
      · exact ThirdPart1Proof ⟨by linarith only [s1],by linarith only [b]⟩ ⟨by linarith only [s0],by linarith only [s2]⟩ ⟨by linarith only [f],by linarith only [g]⟩
      · rcases le_total k (123/256 : ℝ) with s3|s3
        · rcases le_total d (127/128 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell41)) (by norm_num)
            · apply box_matrix_test 126 127 128 <;> norm_num <;> linarith only [s1,s4]
            · apply box_matrix_test 123 124 256 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 122 123 256 <;> norm_num <;> linarith only [f,s3]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell42)) (by norm_num)
            · apply box_matrix_test 127 128 128 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 123 124 256 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 122 123 256 <;> norm_num <;> linarith only [f,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell43)) (by norm_num)
          · apply box_matrix_test 63 64 64 <;> norm_num <;> linarith only [s1,b]
          · apply box_matrix_test 123 124 256 <;> norm_num <;> linarith only [s2,e]
          · apply box_matrix_test 123 124 256 <;> norm_num <;> linarith only [s3,g]

#print axioms thirdCell27
#print axioms thirdCell28
#print axioms thirdCell41
#print axioms thirdCell42
#print axioms thirdCell43
#print axioms ThirdPart2Proof

end
end MaisO51
