import MaisO51.NaturalBoxes
import MaisO51.ThirdPart12
import MaisO51.ThirdPart14

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell87 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 84 85 128) (boxMatrix 0 1 64) = true := by
  decide +kernel

theorem thirdCell88 : natBoxCheck thirdTensor (boxMatrix 232 233 512) (boxMatrix 84 85 128) (boxMatrix 1 2 64) = true := by
  decide +kernel

theorem thirdCell89 : natBoxCheck thirdTensor (boxMatrix 233 234 512) (boxMatrix 84 85 128) (boxMatrix 1 2 64) = true := by
  decide +kernel

theorem thirdCell90 : natBoxCheck thirdTensor (boxMatrix 117 118 256) (boxMatrix 84 85 128) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell91 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 85 86 128) (boxMatrix 0 1 64) = true := by
  decide +kernel

theorem thirdCell92 : natBoxCheck thirdTensor (boxMatrix 116 117 256) (boxMatrix 85 86 128) (boxMatrix 1 2 64) = true := by
  decide +kernel

theorem thirdCell93 : natBoxCheck thirdTensor (boxMatrix 117 118 256) (boxMatrix 85 86 128) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell94 : natBoxCheck thirdTensor (boxMatrix 58 59 128) (boxMatrix 43 44 64) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell95 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 21 22 32) (boxMatrix 0 1 32) = true := by
  decide +kernel

theorem thirdCell158 : natBoxCheck thirdTensor (boxMatrix 58 59 128) (boxMatrix 43 44 64) (boxMatrix 1 2 32) = true := by
  decide +kernel

theorem thirdCell180 : natBoxCheck thirdTensor (boxMatrix 59 60 128) (boxMatrix 43 44 64) (boxMatrix 1 2 32) = true := by
  decide +kernel

theorem ThirdPart15Proof {d h k : ℝ}
    (h0 : d ∈ Icc (29/64 : ℝ) (30/64))
    (h1 : h ∈ Icc (21/32 : ℝ) (22/32))
    (h2 : k ∈ Icc (0/16 : ℝ) (1/16)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (1/32 : ℝ) with s0|s0
  · rcases le_total d (59/128 : ℝ) with s1|s1
    · rcases le_total h (43/64 : ℝ) with s2|s2
      · rcases le_total h (85/128 : ℝ) with s3|s3
        · rcases le_total d (117/256 : ℝ) with s4|s4
          · rcases le_total k (1/64 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell87)) (by norm_num)
              · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s3]
              · apply box_matrix_test 0 1 64 <;> norm_num <;> linarith only [f,s5]
            · rcases le_total d (233/512 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell88)) (by norm_num)
                · apply box_matrix_test 232 233 512 <;> norm_num <;> linarith only [a,s6]
                · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s3]
                · apply box_matrix_test 1 2 64 <;> norm_num <;> linarith only [s5,s0]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell89)) (by norm_num)
                · apply box_matrix_test 233 234 512 <;> norm_num <;> linarith only [s6,s4]
                · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s3]
                · apply box_matrix_test 1 2 64 <;> norm_num <;> linarith only [s5,s0]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell90)) (by norm_num)
            · apply box_matrix_test 117 118 256 <;> norm_num <;> linarith only [s4,s1]
            · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith only [c,s3]
            · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s0]
        · rcases le_total d (117/256 : ℝ) with s4|s4
          · rcases le_total k (1/64 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell91)) (by norm_num)
              · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s3,s2]
              · apply box_matrix_test 0 1 64 <;> norm_num <;> linarith only [f,s5]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell92)) (by norm_num)
              · apply box_matrix_test 116 117 256 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s3,s2]
              · apply box_matrix_test 1 2 64 <;> norm_num <;> linarith only [s5,s0]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell93)) (by norm_num)
            · apply box_matrix_test 117 118 256 <;> norm_num <;> linarith only [s4,s1]
            · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith only [s3,s2]
            · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s0]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell94)) (by norm_num)
        · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s0]
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell95)) (by norm_num)
      · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s1,b]
      · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith only [c,e]
      · apply box_matrix_test 0 1 32 <;> norm_num <;> linarith only [f,s0]
  · rcases le_total d (59/128 : ℝ) with s1|s1
    · rcases le_total h (43/64 : ℝ) with s2|s2
      · exact ThirdPart12Proof ⟨by linarith only [a],by linarith only [s1]⟩ ⟨by linarith only [c],by linarith only [s2]⟩ ⟨by linarith only [s0],by linarith only [g]⟩
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell158)) (by norm_num)
        · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 1 2 32 <;> norm_num <;> linarith only [s0,g]
    · rcases le_total h (43/64 : ℝ) with s2|s2
      · exact ThirdPart14Proof ⟨by linarith only [s1],by linarith only [b]⟩ ⟨by linarith only [c],by linarith only [s2]⟩ ⟨by linarith only [s0],by linarith only [g]⟩
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell180)) (by norm_num)
        · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 1 2 32 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell87
#print axioms thirdCell88
#print axioms thirdCell89
#print axioms thirdCell90
#print axioms thirdCell91
#print axioms thirdCell92
#print axioms thirdCell93
#print axioms thirdCell94
#print axioms thirdCell95
#print axioms thirdCell158
#print axioms thirdCell180
#print axioms ThirdPart15Proof

end
end MaisO51
