import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell125 : natBoxCheck thirdTensor (boxMatrix 1880 1881 4096) (boxMatrix 339 340 512) (boxMatrix 44 45 1024) = true := by
  decide +kernel

theorem thirdCell126 : natBoxCheck thirdTensor (boxMatrix 1881 1882 4096) (boxMatrix 339 340 512) (boxMatrix 44 45 1024) = true := by
  decide +kernel

theorem thirdCell127 : natBoxCheck thirdTensor (boxMatrix 940 941 2048) (boxMatrix 339 340 512) (boxMatrix 45 46 1024) = true := by
  decide +kernel

theorem thirdCell128 : natBoxCheck thirdTensor (boxMatrix 941 942 2048) (boxMatrix 339 340 512) (boxMatrix 44 45 1024) = true := by
  decide +kernel

theorem thirdCell129 : natBoxCheck thirdTensor (boxMatrix 1882 1883 4096) (boxMatrix 339 340 512) (boxMatrix 90 91 2048) = true := by
  decide +kernel

theorem thirdCell130 : natBoxCheck thirdTensor (boxMatrix 1882 1883 4096) (boxMatrix 339 340 512) (boxMatrix 91 92 2048) = true := by
  decide +kernel

theorem thirdCell131 : natBoxCheck thirdTensor (boxMatrix 1883 1884 4096) (boxMatrix 339 340 512) (boxMatrix 45 46 1024) = true := by
  decide +kernel

theorem thirdCell132 : natBoxCheck thirdTensor (boxMatrix 940 941 2048) (boxMatrix 339 340 512) (boxMatrix 23 24 512) = true := by
  decide +kernel

theorem thirdCell133 : natBoxCheck thirdTensor (boxMatrix 1882 1883 4096) (boxMatrix 339 340 512) (boxMatrix 23 24 512) = true := by
  decide +kernel

theorem thirdCell134 : natBoxCheck thirdTensor (boxMatrix 1883 1884 4096) (boxMatrix 339 340 512) (boxMatrix 23 24 512) = true := by
  decide +kernel

theorem ThirdPart8Proof {d h k : ℝ}
    (h0 : d ∈ Icc (470/1024 : ℝ) (471/1024))
    (h1 : h ∈ Icc (339/512 : ℝ) (340/512))
    (h2 : k ∈ Icc (11/256 : ℝ) (12/256)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (23/512 : ℝ) with s0|s0
  · rcases le_total d (941/2048 : ℝ) with s1|s1
    · rcases le_total k (45/1024 : ℝ) with s2|s2
      · rcases le_total d (1881/4096 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell125)) (by norm_num)
          · apply box_matrix_test 1880 1881 4096 <;> norm_num <;> linarith only [a,s3]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
          · apply box_matrix_test 44 45 1024 <;> norm_num <;> linarith only [f,s2]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell126)) (by norm_num)
          · apply box_matrix_test 1881 1882 4096 <;> norm_num <;> linarith only [s3,s1]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
          · apply box_matrix_test 44 45 1024 <;> norm_num <;> linarith only [f,s2]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell127)) (by norm_num)
        · apply box_matrix_test 940 941 2048 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 45 46 1024 <;> norm_num <;> linarith only [s2,s0]
    · rcases le_total k (45/1024 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell128)) (by norm_num)
        · apply box_matrix_test 941 942 2048 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 44 45 1024 <;> norm_num <;> linarith only [f,s2]
      · rcases le_total d (1883/4096 : ℝ) with s3|s3
        · rcases le_total k (91/2048 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell129)) (by norm_num)
            · apply box_matrix_test 1882 1883 4096 <;> norm_num <;> linarith only [s1,s3]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
            · apply box_matrix_test 90 91 2048 <;> norm_num <;> linarith only [s2,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell130)) (by norm_num)
            · apply box_matrix_test 1882 1883 4096 <;> norm_num <;> linarith only [s1,s3]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
            · apply box_matrix_test 91 92 2048 <;> norm_num <;> linarith only [s4,s0]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell131)) (by norm_num)
          · apply box_matrix_test 1883 1884 4096 <;> norm_num <;> linarith only [s3,b]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
          · apply box_matrix_test 45 46 1024 <;> norm_num <;> linarith only [s2,s0]
  · rcases le_total d (941/2048 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell132)) (by norm_num)
      · apply box_matrix_test 940 941 2048 <;> norm_num <;> linarith only [a,s1]
      · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
      · apply box_matrix_test 23 24 512 <;> norm_num <;> linarith only [s0,g]
    · rcases le_total d (1883/4096 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell133)) (by norm_num)
        · apply box_matrix_test 1882 1883 4096 <;> norm_num <;> linarith only [s1,s2]
        · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 23 24 512 <;> norm_num <;> linarith only [s0,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell134)) (by norm_num)
        · apply box_matrix_test 1883 1884 4096 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [c,e]
        · apply box_matrix_test 23 24 512 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell125
#print axioms thirdCell126
#print axioms thirdCell127
#print axioms thirdCell128
#print axioms thirdCell129
#print axioms thirdCell130
#print axioms thirdCell131
#print axioms thirdCell132
#print axioms thirdCell133
#print axioms thirdCell134
#print axioms ThirdPart8Proof

end
end MaisO51
