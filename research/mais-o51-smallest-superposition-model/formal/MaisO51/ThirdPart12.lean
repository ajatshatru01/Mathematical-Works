import MaisO51.NaturalBoxes
import MaisO51.ThirdPart10
import MaisO51.ThirdPart11

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell96 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 168 169 256) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell97 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 169 170 256) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell98 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 84 85 128) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell139 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 84 85 128) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell151 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 85 86 128) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell152 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 85 86 128) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell153 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 85 86 128) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell154 : natBoxCheck thirdTensor (boxMatrix 117 118 256) (boxMatrix 85 86 128) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell155 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 85 86 128) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell156 : natBoxCheck thirdTensor (boxMatrix 235 236 512) (boxMatrix 85 86 128) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell157 : natBoxCheck thirdTensor (boxMatrix 117 118 256) (boxMatrix 85 86 128) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem ThirdPart12Proof {d h k : ℝ}
    (h0 : d ∈ Icc (58/128 : ℝ) (59/128))
    (h1 : h ∈ Icc (42/64 : ℝ) (43/64))
    (h2 : k ∈ Icc (1/32 : ℝ) (2/32)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (85/128 : ℝ) with s0|s0
  · rcases le_total k (3/64 : ℝ) with s1|s1
    · rcases le_total d (117/256 : ℝ) with s2|s2
      · rcases le_total k (5/128 : ℝ) with s3|s3
        · rcases le_total h (169/256 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell96)) (by norm_num)
            · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s4]
            · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s3]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell97)) (by norm_num)
            · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s4,s0]
            · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell98)) (by norm_num)
          · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s2]
          · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s0]
          · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s3,s1]
      · exact ThirdPart10Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [s0]⟩ ⟨by linarith only [f],by linarith only [s1]⟩
    · rcases le_total d (117/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell139)) (by norm_num)
        · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s1,g]
      · exact ThirdPart11Proof ⟨by linarith only [s2],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [s0]⟩ ⟨by linarith only [s1],by linarith only [g]⟩
  · rcases le_total d (117/256 : ℝ) with s1|s1
    · rcases le_total k (3/64 : ℝ) with s2|s2
      · rcases le_total k (5/128 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell151)) (by norm_num)
          · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s1]
          · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell152)) (by norm_num)
          · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s1]
          · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s3,s2]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell153)) (by norm_num)
        · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s2,g]
    · rcases le_total k (3/64 : ℝ) with s2|s2
      · rcases le_total k (5/128 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell154)) (by norm_num)
          · apply box_matrix_test 117 118 256 <;> norm_num <;> linarith only [s1,b]
          · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s3]
        · rcases le_total d (235/512 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell155)) (by norm_num)
            · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [s1,s4]
            · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
            · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s3,s2]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell156)) (by norm_num)
            · apply box_matrix_test 235 236 512 <;> norm_num <;> linarith only [s4,b]
            · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
            · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s3,s2]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell157)) (by norm_num)
        · apply box_matrix_test 117 118 256 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s0,e]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [s2,g]

#print axioms thirdCell96
#print axioms thirdCell97
#print axioms thirdCell98
#print axioms thirdCell139
#print axioms thirdCell151
#print axioms thirdCell152
#print axioms thirdCell153
#print axioms thirdCell154
#print axioms thirdCell155
#print axioms thirdCell156
#print axioms thirdCell157
#print axioms ThirdPart12Proof

end
end MaisO51
