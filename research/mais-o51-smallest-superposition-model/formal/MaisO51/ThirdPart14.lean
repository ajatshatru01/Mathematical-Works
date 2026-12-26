import MaisO51.NaturalBoxes
import MaisO51.ThirdPart13

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell159 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 168 169 256) (boxMatrix 2 3 64) = true := by
  decide +kernel

theorem thirdCell160 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 169 170 256) (boxMatrix 2 3 64) = true := by
  decide +kernel

theorem thirdCell161 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 85 86 128) (boxMatrix 2 3 64) = true := by
  decide +kernel

theorem thirdCell177 : natBoxCheck thirdTensor (boxMatrix 118 119 256) (boxMatrix 85 86 128) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell178 : natBoxCheck thirdTensor (boxMatrix 119 120 256) (boxMatrix 84 85 128) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell179 : natBoxCheck thirdTensor (boxMatrix 119 120 256) (boxMatrix 85 86 128) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem ThirdPart14Proof {d h k : ℝ}
    (h0 : d ∈ Icc (59/128 : ℝ) (60/128))
    (h1 : h ∈ Icc (42/64 : ℝ) (43/64))
    (h2 : k ∈ Icc (1/32 : ℝ) (2/32)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (3/64 : ℝ) with s0|s0
  · rcases le_total h (85/128 : ℝ) with s1|s1
    · rcases le_total h (169/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell159)) (by norm_num)
        · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [a,b]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s2]
        · apply box_matrix_test 2 3 64 <;> norm_num <;> linarith only [f,s0]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell160)) (by norm_num)
        · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [a,b]
        · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s2,s1]
        · apply box_matrix_test 2 3 64 <;> norm_num <;> linarith only [f,s0]
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell161)) (by norm_num)
      · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s1,e]
      · apply box_matrix_test 2 3 64 <;> norm_num <;> linarith only [f,s0]
  · rcases le_total d (119/256 : ℝ) with s1|s1
    · rcases le_total h (85/128 : ℝ) with s2|s2
      · exact ThirdPart13Proof ⟨by linarith only [a],by linarith only [s1]⟩ ⟨by linarith only [c],by linarith only [s2]⟩ ⟨by linarith only [s0],by linarith only [g]⟩
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell177)) (by norm_num)
        · apply box_matrix_test 118 119 256 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s0,g]
    · rcases le_total h (85/128 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell178)) (by norm_num)
        · apply box_matrix_test 119 120 256 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s2]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s0,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell179)) (by norm_num)
        · apply box_matrix_test 119 120 256 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell159
#print axioms thirdCell160
#print axioms thirdCell161
#print axioms thirdCell177
#print axioms thirdCell178
#print axioms thirdCell179
#print axioms ThirdPart14Proof

end
end MaisO51
