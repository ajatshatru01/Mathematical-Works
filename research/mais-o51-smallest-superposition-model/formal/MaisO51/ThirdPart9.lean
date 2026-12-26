import MaisO51.NaturalBoxes
import MaisO51.ThirdPart8

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell116 : natBoxCheck thirdTensor (boxMatrix 940 941 2048) (boxMatrix 676 677 1024) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell117 : natBoxCheck thirdTensor (boxMatrix 1880 1881 4096) (boxMatrix 677 678 1024) (boxMatrix 20 21 512) = true := by
  decide +kernel

theorem thirdCell118 : natBoxCheck thirdTensor (boxMatrix 1881 1882 4096) (boxMatrix 1354 1355 2048) (boxMatrix 20 21 512) = true := by
  decide +kernel

theorem thirdCell119 : natBoxCheck thirdTensor (boxMatrix 1881 1882 4096) (boxMatrix 1355 1356 2048) (boxMatrix 20 21 512) = true := by
  decide +kernel

theorem thirdCell120 : natBoxCheck thirdTensor (boxMatrix 941 942 2048) (boxMatrix 676 677 1024) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell121 : natBoxCheck thirdTensor (boxMatrix 941 942 2048) (boxMatrix 677 678 1024) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell122 : natBoxCheck thirdTensor (boxMatrix 940 941 2048) (boxMatrix 339 340 512) (boxMatrix 20 21 512) = true := by
  decide +kernel

theorem thirdCell123 : natBoxCheck thirdTensor (boxMatrix 940 941 2048) (boxMatrix 339 340 512) (boxMatrix 21 22 512) = true := by
  decide +kernel

theorem thirdCell124 : natBoxCheck thirdTensor (boxMatrix 941 942 2048) (boxMatrix 339 340 512) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell135 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 338 339 512) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell136 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 339 340 512) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell137 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 339 340 512) (boxMatrix 22 23 512) = true := by
  decide +kernel

theorem thirdCell138 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 339 340 512) (boxMatrix 23 24 512) = true := by
  decide +kernel

theorem ThirdPart9Proof {d h k : ℝ}
    (h0 : d ∈ Icc (235/512 : ℝ) (236/512))
    (h1 : h ∈ Icc (169/256 : ℝ) (170/256))
    (h2 : k ∈ Icc (5/128 : ℝ) (6/128)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total d (471/1024 : ℝ) with s0|s0
  · rcases le_total k (11/256 : ℝ) with s1|s1
    · rcases le_total h (339/512 : ℝ) with s2|s2
      · rcases le_total d (941/2048 : ℝ) with s3|s3
        · rcases le_total h (677/1024 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell116)) (by norm_num)
            · apply box_matrix_test 940 941 2048 <;> norm_num <;> linarith only [a,s3]
            · apply box_matrix_test 676 677 1024 <;> norm_num <;> linarith only [c,s4]
            · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [f,s1]
          · rcases le_total d (1881/4096 : ℝ) with s5|s5
            · rcases le_total k (21/512 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell117)) (by norm_num)
                · apply box_matrix_test 1880 1881 4096 <;> norm_num <;> linarith only [a,s5]
                · apply box_matrix_test 677 678 1024 <;> norm_num <;> linarith only [s4,s2]
                · apply box_matrix_test 20 21 512 <;> norm_num <;> linarith only [f,s6]
              · right
                exact ⟨⟨by linarith only [a],by linarith only [s5]⟩,
                  ⟨by linarith only [s4],by linarith only [s2]⟩,⟨by linarith only [s6],by linarith only [s1]⟩⟩
            · rcases le_total h (1355/2048 : ℝ) with s6|s6
              · rcases le_total k (21/512 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell118)) (by norm_num)
                  · apply box_matrix_test 1881 1882 4096 <;> norm_num <;> linarith only [s5,s3]
                  · apply box_matrix_test 1354 1355 2048 <;> norm_num <;> linarith only [s4,s6]
                  · apply box_matrix_test 20 21 512 <;> norm_num <;> linarith only [f,s7]
                · right
                  exact ⟨⟨by linarith only [s5],by linarith only [s3]⟩,
                    ⟨by linarith only [s4],by linarith only [s6]⟩,⟨by linarith only [s7],by linarith only [s1]⟩⟩
              · rcases le_total k (21/512 : ℝ) with s7|s7
                · left
                  unfold thirdCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell119)) (by norm_num)
                  · apply box_matrix_test 1881 1882 4096 <;> norm_num <;> linarith only [s5,s3]
                  · apply box_matrix_test 1355 1356 2048 <;> norm_num <;> linarith only [s6,s2]
                  · apply box_matrix_test 20 21 512 <;> norm_num <;> linarith only [f,s7]
                · right
                  exact ⟨⟨by linarith only [s5],by linarith only [s3]⟩,
                    ⟨by linarith only [s6],by linarith only [s2]⟩,⟨by linarith only [s7],by linarith only [s1]⟩⟩
        · rcases le_total h (677/1024 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell120)) (by norm_num)
            · apply box_matrix_test 941 942 2048 <;> norm_num <;> linarith only [s3,s0]
            · apply box_matrix_test 676 677 1024 <;> norm_num <;> linarith only [c,s4]
            · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [f,s1]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell121)) (by norm_num)
            · apply box_matrix_test 941 942 2048 <;> norm_num <;> linarith only [s3,s0]
            · apply box_matrix_test 677 678 1024 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [f,s1]
      · rcases le_total d (941/2048 : ℝ) with s3|s3
        · rcases le_total k (21/512 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell122)) (by norm_num)
            · apply box_matrix_test 940 941 2048 <;> norm_num <;> linarith only [a,s3]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 20 21 512 <;> norm_num <;> linarith only [f,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell123)) (by norm_num)
            · apply box_matrix_test 940 941 2048 <;> norm_num <;> linarith only [a,s3]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s2,e]
            · apply box_matrix_test 21 22 512 <;> norm_num <;> linarith only [s4,s1]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell124)) (by norm_num)
          · apply box_matrix_test 941 942 2048 <;> norm_num <;> linarith only [s3,s0]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s2,e]
          · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total h (339/512 : ℝ) with s2|s2
      · right
        exact ⟨⟨by linarith only [a],by linarith only [s0]⟩,
          ⟨by linarith only [c],by linarith only [s2]⟩,⟨by linarith only [s1],by linarith only [g]⟩⟩
      · exact ThirdPart8Proof ⟨by linarith only [a],by linarith only [s0]⟩ ⟨by linarith only [s2],by linarith only [e]⟩ ⟨by linarith only [s1],by linarith only [g]⟩
  · rcases le_total h (339/512 : ℝ) with s1|s1
    · rcases le_total k (11/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell135)) (by norm_num)
        · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s0,b]
        · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [c,s1]
        · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [f,s2]
      · right
        exact ⟨⟨by linarith only [s0],by linarith only [b]⟩,
          ⟨by linarith only [c],by linarith only [s1]⟩,⟨by linarith only [s2],by linarith only [g]⟩⟩
    · rcases le_total k (11/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell136)) (by norm_num)
        · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s0,b]
        · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
        · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [f,s2]
      · rcases le_total k (23/512 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell137)) (by norm_num)
          · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s0,b]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
          · apply box_matrix_test 22 23 512 <;> norm_num <;> linarith only [s2,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell138)) (by norm_num)
          · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s0,b]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
          · apply box_matrix_test 23 24 512 <;> norm_num <;> linarith only [s3,g]

#print axioms thirdCell116
#print axioms thirdCell117
#print axioms thirdCell118
#print axioms thirdCell119
#print axioms thirdCell120
#print axioms thirdCell121
#print axioms thirdCell122
#print axioms thirdCell123
#print axioms thirdCell124
#print axioms thirdCell135
#print axioms thirdCell136
#print axioms thirdCell137
#print axioms thirdCell138
#print axioms ThirdPart9Proof

end
end MaisO51
