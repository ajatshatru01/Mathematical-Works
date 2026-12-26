import MaisO51.NaturalBoxes
import MaisO51.ThirdPart9

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem thirdCell99 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 168 169 256) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell100 : natBoxCheck thirdTensor (boxMatrix 468 469 1024) (boxMatrix 338 339 512) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell101 : natBoxCheck thirdTensor (boxMatrix 468 469 1024) (boxMatrix 339 340 512) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell102 : natBoxCheck thirdTensor (boxMatrix 469 470 1024) (boxMatrix 338 339 512) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell103 : natBoxCheck thirdTensor (boxMatrix 469 470 1024) (boxMatrix 339 340 512) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell104 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 168 169 256) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell105 : natBoxCheck thirdTensor (boxMatrix 468 469 1024) (boxMatrix 338 339 512) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell106 : natBoxCheck thirdTensor (boxMatrix 469 470 1024) (boxMatrix 338 339 512) (boxMatrix 20 21 512) = true := by
  decide +kernel

theorem thirdCell107 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 338 339 512) (boxMatrix 11 12 256) = true := by
  decide +kernel

theorem thirdCell108 : natBoxCheck thirdTensor (boxMatrix 468 469 1024) (boxMatrix 339 340 512) (boxMatrix 10 11 256) = true := by
  decide +kernel

theorem thirdCell109 : natBoxCheck thirdTensor (boxMatrix 469 470 1024) (boxMatrix 339 340 512) (boxMatrix 20 21 512) = true := by
  decide +kernel

theorem thirdCell110 : natBoxCheck thirdTensor (boxMatrix 469 470 1024) (boxMatrix 339 340 512) (boxMatrix 21 22 512) = true := by
  decide +kernel

theorem thirdCell111 : natBoxCheck thirdTensor (boxMatrix 234 235 512) (boxMatrix 339 340 512) (boxMatrix 11 12 256) = true := by
  decide +kernel

theorem thirdCell112 : natBoxCheck thirdTensor (boxMatrix 235 236 512) (boxMatrix 168 169 256) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem thirdCell113 : natBoxCheck thirdTensor (boxMatrix 470 471 1024) (boxMatrix 168 169 256) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell114 : natBoxCheck thirdTensor (boxMatrix 471 472 1024) (boxMatrix 168 169 256) (boxMatrix 5 6 128) = true := by
  decide +kernel

theorem thirdCell115 : natBoxCheck thirdTensor (boxMatrix 235 236 512) (boxMatrix 169 170 256) (boxMatrix 4 5 128) = true := by
  decide +kernel

theorem ThirdPart10Proof {d h k : ℝ}
    (h0 : d ∈ Icc (117/256 : ℝ) (118/256))
    (h1 : h ∈ Icc (84/128 : ℝ) (85/128))
    (h2 : k ∈ Icc (2/64 : ℝ) (3/64)) :
    0 < thirdCommon d h k ∨ thirdBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total d (235/512 : ℝ) with s0|s0
  · rcases le_total k (5/128 : ℝ) with s1|s1
    · rcases le_total h (169/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell99)) (by norm_num)
        · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [a,s0]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s2]
        · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s1]
      · rcases le_total d (469/1024 : ℝ) with s3|s3
        · rcases le_total h (339/512 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell100)) (by norm_num)
            · apply box_matrix_test 468 469 1024 <;> norm_num <;> linarith only [a,s3]
            · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s1]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell101)) (by norm_num)
            · apply box_matrix_test 468 469 1024 <;> norm_num <;> linarith only [a,s3]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s4,e]
            · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s1]
        · rcases le_total h (339/512 : ℝ) with s4|s4
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell102)) (by norm_num)
            · apply box_matrix_test 469 470 1024 <;> norm_num <;> linarith only [s3,s0]
            · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s2,s4]
            · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s1]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell103)) (by norm_num)
            · apply box_matrix_test 469 470 1024 <;> norm_num <;> linarith only [s3,s0]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s4,e]
            · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total h (169/256 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell104)) (by norm_num)
        · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [a,s0]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s2]
        · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s1,g]
      · rcases le_total h (339/512 : ℝ) with s3|s3
        · rcases le_total k (11/256 : ℝ) with s4|s4
          · rcases le_total d (469/1024 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell105)) (by norm_num)
              · apply box_matrix_test 468 469 1024 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s2,s3]
              · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [s1,s4]
            · rcases le_total k (21/512 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell106)) (by norm_num)
                · apply box_matrix_test 469 470 1024 <;> norm_num <;> linarith only [s5,s0]
                · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s2,s3]
                · apply box_matrix_test 20 21 512 <;> norm_num <;> linarith only [s1,s6]
              · right
                exact ⟨⟨by linarith only [s5],by linarith only [s0]⟩,
                  ⟨by linarith only [s2],by linarith only [s3]⟩,⟨by linarith only [s6],by linarith only [s4]⟩⟩
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell107)) (by norm_num)
            · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [a,s0]
            · apply box_matrix_test 338 339 512 <;> norm_num <;> linarith only [s2,s3]
            · apply box_matrix_test 11 12 256 <;> norm_num <;> linarith only [s4,g]
        · rcases le_total k (11/256 : ℝ) with s4|s4
          · rcases le_total d (469/1024 : ℝ) with s5|s5
            · left
              unfold thirdCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell108)) (by norm_num)
              · apply box_matrix_test 468 469 1024 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s3,e]
              · apply box_matrix_test 10 11 256 <;> norm_num <;> linarith only [s1,s4]
            · rcases le_total k (21/512 : ℝ) with s6|s6
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell109)) (by norm_num)
                · apply box_matrix_test 469 470 1024 <;> norm_num <;> linarith only [s5,s0]
                · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s3,e]
                · apply box_matrix_test 20 21 512 <;> norm_num <;> linarith only [s1,s6]
              · left
                unfold thirdCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell110)) (by norm_num)
                · apply box_matrix_test 469 470 1024 <;> norm_num <;> linarith only [s5,s0]
                · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s3,e]
                · apply box_matrix_test 21 22 512 <;> norm_num <;> linarith only [s6,s4]
          · left
            unfold thirdCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell111)) (by norm_num)
            · apply box_matrix_test 234 235 512 <;> norm_num <;> linarith only [a,s0]
            · apply box_matrix_test 339 340 512 <;> norm_num <;> linarith only [s3,e]
            · apply box_matrix_test 11 12 256 <;> norm_num <;> linarith only [s4,g]
  · rcases le_total h (169/256 : ℝ) with s1|s1
    · rcases le_total k (5/128 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell112)) (by norm_num)
        · apply box_matrix_test 235 236 512 <;> norm_num <;> linarith only [s0,b]
        · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
        · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s2]
      · rcases le_total d (471/1024 : ℝ) with s3|s3
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell113)) (by norm_num)
          · apply box_matrix_test 470 471 1024 <;> norm_num <;> linarith only [s0,s3]
          · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
          · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s2,g]
        · left
          unfold thirdCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell114)) (by norm_num)
          · apply box_matrix_test 471 472 1024 <;> norm_num <;> linarith only [s3,b]
          · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith only [c,s1]
          · apply box_matrix_test 5 6 128 <;> norm_num <;> linarith only [s2,g]
    · rcases le_total k (5/128 : ℝ) with s2|s2
      · left
        unfold thirdCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid thirdCell115)) (by norm_num)
        · apply box_matrix_test 235 236 512 <;> norm_num <;> linarith only [s0,b]
        · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith only [s1,e]
        · apply box_matrix_test 4 5 128 <;> norm_num <;> linarith only [f,s2]
      · exact ThirdPart9Proof ⟨by linarith only [s0],by linarith only [b]⟩ ⟨by linarith only [s1],by linarith only [e]⟩ ⟨by linarith only [s2],by linarith only [g]⟩

#print axioms thirdCell99
#print axioms thirdCell100
#print axioms thirdCell101
#print axioms thirdCell102
#print axioms thirdCell103
#print axioms thirdCell104
#print axioms thirdCell105
#print axioms thirdCell106
#print axioms thirdCell107
#print axioms thirdCell108
#print axioms thirdCell109
#print axioms thirdCell110
#print axioms thirdCell111
#print axioms thirdCell112
#print axioms thirdCell113
#print axioms thirdCell114
#print axioms thirdCell115
#print axioms ThirdPart10Proof

end
end MaisO51
