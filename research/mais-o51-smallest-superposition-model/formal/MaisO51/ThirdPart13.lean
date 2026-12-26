import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell162 : natBoxCheck thirdTensor (boxMatrix 472 473 1024) (boxMatrix 168 169 256) (boxMatrix 12 13 256) = true := by
  decide +kernel

theorem thirdCell163 : natBoxCheck thirdTensor (boxMatrix 473 474 1024) (boxMatrix 168 169 256) (boxMatrix 12 13 256) = true := by
  decide +kernel

theorem thirdCell164 : natBoxCheck thirdTensor (boxMatrix 472 473 1024) (boxMatrix 168 169 256) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell165 : natBoxCheck thirdTensor (boxMatrix 473 474 1024) (boxMatrix 168 169 256) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell166 : natBoxCheck thirdTensor (boxMatrix 237 238 512) (boxMatrix 168 169 256) (boxMatrix 6 7 128) = true := by
  decide +kernel

theorem thirdCell167 : natBoxCheck thirdTensor (boxMatrix 473 474 1024) (boxMatrix 338 339 512) (boxMatrix 12 13 256) = true := by
  decide +kernel

theorem thirdCell168 : natBoxCheck thirdTensor (boxMatrix 236 237 512) (boxMatrix 339 340 512) (boxMatrix 12 13 256) = true := by
  decide +kernel

theorem thirdCell169 : natBoxCheck thirdTensor (boxMatrix 472 473 1024) (boxMatrix 338 339 512) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell170 : natBoxCheck thirdTensor (boxMatrix 472 473 1024) (boxMatrix 339 340 512) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell171 : natBoxCheck thirdTensor (boxMatrix 473 474 1024) (boxMatrix 169 170 256) (boxMatrix 13 14 256) = true := by
  decide +kernel

theorem thirdCell172 : natBoxCheck thirdTensor (boxMatrix 237 238 512) (boxMatrix 169 170 256) (boxMatrix 6 7 128) = true := by
  decide +kernel

theorem thirdCell173 : natBoxCheck thirdTensor (boxMatrix 236 237 512) (boxMatrix 168 169 256) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem thirdCell174 : natBoxCheck thirdTensor (boxMatrix 236 237 512) (boxMatrix 169 170 256) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem thirdCell175 : natBoxCheck thirdTensor (boxMatrix 237 238 512) (boxMatrix 168 169 256) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem thirdCell176 : natBoxCheck thirdTensor (boxMatrix 237 238 512) (boxMatrix 169 170 256) (boxMatrix 7 8 128) = true := by
  decide +kernel

theorem ThirdPart13Proof {d h k : ℝ}
    (h0 : d ∈ Icc (118/256 : ℝ) (119/256))
    (h1 : h ∈ Icc (84/128 : ℝ) (85/128))
    (h2 : k ∈ Icc (3/64 : ℝ) (4/64)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total k (7/128 : ℝ) with s0|s0
  · rcases le_total h (169/256 : ℝ) with s1|s1
    · rcases le_total d (237/512 : ℝ) with s2|s2
      · rcases le_total k (13/256 : ℝ) with s3|s3
        · rcases le_total d (473/1024 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell162)) (by norm_num)
            · apply box_matrix_test 472 473 1024 <;> norm_num <;> linarith only [a,s4]
            · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
            · apply box_matrix_test 12 13 256 <;> norm_num <;> linarith only [f,s3]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell163)) (by norm_num)
            · apply box_matrix_test 473 474 1024 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
            · apply box_matrix_test 12 13 256 <;> norm_num <;> linarith only [f,s3]
        · rcases le_total d (473/1024 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell164)) (by norm_num)
            · apply box_matrix_test 472 473 1024 <;> norm_num <;> linarith only [a,s4]
            · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
            · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s3,s0]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell165)) (by norm_num)
            · apply box_matrix_test 473 474 1024 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
            · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s3,s0]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell166)) (by norm_num)
        · apply box_matrix_test 237 238 512 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
        · apply box_matrix_test 6 7 128 <;> norm_num <;> linarith only [f,s0]
    · rcases le_total d (237/512 : ℝ) with s2|s2
      · rcases le_total k (13/256 : ℝ) with s3|s3
        · rcases le_total h (339/512 : ℝ) with s4|s4
          · rcases le_total d (473/1024 : ℝ) with s5|s5
            · right
              exact ⟨⟨by linarith only [a],by linarith only [s5]⟩,
                ⟨by linarith only [s1],by linarith only [s4]⟩,⟨by linarith only [f],by linarith only [s3]⟩⟩
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell167)) (by norm_num)
              · apply box_matrix_test 473 474 1024 <;> norm_num <;> linarith only [s5,s2]
              · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s1,s4]
              · apply box_matrix_test 12 13 256 <;> norm_num <;> linarith only [f,s3]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell168)) (by norm_num)
            · apply box_matrix_test 236 237 512 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s4,e]
            · apply box_matrix_test 12 13 256 <;> norm_num <;> linarith only [f,s3]
        · rcases le_total d (473/1024 : ℝ) with s4|s4
          · rcases le_total h (339/512 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell169)) (by norm_num)
              · apply box_matrix_test 472 473 1024 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s1,s5]
              · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s3,s0]
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell170)) (by norm_num)
              · apply box_matrix_test 472 473 1024 <;> norm_num <;> linarith only [a,s4]
              · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s5,e]
              · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s3,s0]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell171)) (by norm_num)
            · apply box_matrix_test 473 474 1024 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s1,e]
            · apply box_matrix_test 13 14 256 <;> norm_num <;> linarith only [s3,s0]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell172)) (by norm_num)
        · apply box_matrix_test 237 238 512 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s1,e]
        · apply box_matrix_test 6 7 128 <;> norm_num <;> linarith only [f,s0]
  · rcases le_total d (237/512 : ℝ) with s1|s1
    · rcases le_total h (169/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell173)) (by norm_num)
        · apply box_matrix_test 236 237 512 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s2]
        · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s0,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell174)) (by norm_num)
        · apply box_matrix_test 236 237 512 <;> norm_num <;> linarith only [a,s1]
        · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s0,g]
    · rcases le_total h (169/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell175)) (by norm_num)
        · apply box_matrix_test 237 238 512 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s2]
        · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s0,g]
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell176)) (by norm_num)
        · apply box_matrix_test 237 238 512 <;> norm_num <;> linarith only [s1,b]
        · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s2,e]
        · apply box_matrix_test 7 8 128 <;> norm_num <;> linarith only [s0,g]

#print axioms thirdCell162
#print axioms thirdCell163
#print axioms thirdCell164
#print axioms thirdCell165
#print axioms thirdCell166
#print axioms thirdCell167
#print axioms thirdCell168
#print axioms thirdCell169
#print axioms thirdCell170
#print axioms thirdCell171
#print axioms thirdCell172
#print axioms thirdCell173
#print axioms thirdCell174
#print axioms thirdCell175
#print axioms thirdCell176
#print axioms ThirdPart13Proof

end
end MaisO51
