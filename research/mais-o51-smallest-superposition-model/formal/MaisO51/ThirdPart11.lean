import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell140 : natBoxCheck thirdTensor (boxMatrix 117 118 256) (boxMatrix 168 169 256) (boxMatrix 6 7 128) = true := by
  decide +kernel

theorem thirdCell141 : natBoxCheck thirdTensor (boxMatrix 117 118 256) (boxMatrix 168 169 256) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem thirdCell142 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 338 339 512) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell143 : natBoxCheck thirdTensor (boxMatrix 470 471 1024) (boxMatrix 338 339 512) (boxMatrix 6 7 128) = true := by
  decide +kernel

theorem thirdCell144 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 338 339 512) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell145 : natBoxCheck thirdTensor (boxMatrix 235 236 512) (boxMatrix 338 339 512) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem thirdCell146 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 339 340 512) (boxMatrix 3 4 64) = true := by
  decide +kernel

theorem thirdCell147 : natBoxCheck thirdTensor (boxMatrix 470 471 1024) (boxMatrix 339 340 512) (boxMatrix 6 7 128) = true := by
  decide +kernel

theorem thirdCell148 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 339 340 512) (boxMatrix 12 13 256) = true := by
  decide +kernel

theorem thirdCell149 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 339 340 512) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell150 : natBoxCheck thirdTensor (boxMatrix 235 236 512) (boxMatrix 339 340 512) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem ThirdPart11Proof {d h k : ℝ}
    (h0 : d ∈ Icc (117/256 : ℝ) (118/256))
    (h1 : h ∈ Icc (84/128 : ℝ) (85/128))
    (h2 : k ∈ Icc (3/64 : ℝ) (4/64)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (169/256 : ℝ) with s0|s0
  · rcases le_total k (7/128 : ℝ) with s1|s1
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell140)) (by norm_num)
      · apply box_matrix_test 117 118 256 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 6 7 128 <;> norm_num <;> linarith only [f,s1]
    · left
      unfold thirdCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell141)) (by norm_num)
      · apply box_matrix_test 117 118 256 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s1,g]
  · rcases le_total h (339/512 : ℝ) with s1|s1
    · rcases le_total d (235/512 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell142)) (by norm_num)
        · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s0,s1]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [f,g]
      · rcases le_total k (7/128 : ℝ) with s3|s3
        · rcases le_total d (471/1024 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell143)) (by norm_num)
            · apply box_matrix_test 470 471 1024 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s0,s1]
            · apply box_matrix_test 6 7 128 <;> norm_num <;> linarith only [f,s3]
          · rcases le_total k (13/256 : ℝ) with s5|s5
            · right
              exact ⟨⟨by linarith only [s4],by linarith only [b]⟩,
                ⟨by linarith only [s0],by linarith only [s1]⟩,⟨by linarith only [f],by linarith only [s5]⟩⟩
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell144)) (by norm_num)
              · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s0,s1]
              · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s5,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell145)) (by norm_num)
          · apply box_matrix_test 235 236 512 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s0,s1]
          · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s3,g]
    · rcases le_total d (235/512 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell146)) (by norm_num)
        · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [a,s2]
        · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
        · apply box_matrix_test 3 4 64 <;> norm_num <;> linarith only [f,g]
      · rcases le_total k (7/128 : ℝ) with s3|s3
        · rcases le_total d (471/1024 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell147)) (by norm_num)
            · apply box_matrix_test 470 471 1024 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
            · apply box_matrix_test 6 7 128 <;> norm_num <;> linarith only [f,s3]
          · rcases le_total k (13/256 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell148)) (by norm_num)
              · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
              · apply box_matrix_test 12 13 256 <;> norm_num <;> linarith only [f,s5]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell149)) (by norm_num)
              · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s4,b]
              · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
              · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s5,s3]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell150)) (by norm_num)
          · apply box_matrix_test 235 236 512 <;> norm_num <;> linarith only [s2,b]
          · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s1,e]
          · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s3,g]

#print axioms thirdCell140
#print axioms thirdCell141
#print axioms thirdCell142
#print axioms thirdCell143
#print axioms thirdCell144
#print axioms thirdCell145
#print axioms thirdCell146
#print axioms thirdCell147
#print axioms thirdCell148
#print axioms thirdCell149
#print axioms thirdCell150
#print axioms ThirdPart11Proof

end
end MaisO51
