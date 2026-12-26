import MaisO51.CoTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem coCell37 : natBoxCheck coTensor (boxMatrix 25 26 32) (boxMatrix 54 55 64) (boxMatrix 60 61 64) = true := by
  decide +kernel

theorem coCell38 : natBoxCheck coTensor (boxMatrix 100 101 128) (boxMatrix 54 55 64) (boxMatrix 122 123 128) = true := by
  decide +kernel

theorem coCell39 : natBoxCheck coTensor (boxMatrix 101 102 128) (boxMatrix 54 55 64) (boxMatrix 122 123 128) = true := by
  decide +kernel

theorem coCell40 : natBoxCheck coTensor (boxMatrix 100 101 128) (boxMatrix 54 55 64) (boxMatrix 246 247 256) = true := by
  decide +kernel

theorem coCell41 : natBoxCheck coTensor (boxMatrix 101 102 128) (boxMatrix 54 55 64) (boxMatrix 246 247 256) = true := by
  decide +kernel

theorem coCell42 : natBoxCheck coTensor (boxMatrix 50 51 64) (boxMatrix 54 55 64) (boxMatrix 247 248 256) = true := by
  decide +kernel

theorem coCell43 : natBoxCheck coTensor (boxMatrix 51 52 64) (boxMatrix 54 55 64) (boxMatrix 61 62 64) = true := by
  decide +kernel

theorem coCell44 : natBoxCheck coTensor (boxMatrix 25 26 32) (boxMatrix 55 56 64) (boxMatrix 60 61 64) = true := by
  decide +kernel

theorem coCell45 : natBoxCheck coTensor (boxMatrix 50 51 64) (boxMatrix 55 56 64) (boxMatrix 122 123 128) = true := by
  decide +kernel

theorem coCell46 : natBoxCheck coTensor (boxMatrix 51 52 64) (boxMatrix 55 56 64) (boxMatrix 122 123 128) = true := by
  decide +kernel

theorem coCell47 : natBoxCheck coTensor (boxMatrix 101 102 128) (boxMatrix 110 111 128) (boxMatrix 246 247 256) = true := by
  decide +kernel

theorem coCell48 : natBoxCheck coTensor (boxMatrix 101 102 128) (boxMatrix 440 441 512) (boxMatrix 247 248 256) = true := by
  decide +kernel

theorem coCell49 : natBoxCheck coTensor (boxMatrix 50 51 64) (boxMatrix 441 442 512) (boxMatrix 247 248 256) = true := by
  decide +kernel

theorem coCell50 : natBoxCheck coTensor (boxMatrix 50 51 64) (boxMatrix 221 222 256) (boxMatrix 247 248 256) = true := by
  decide +kernel

theorem coCell51 : natBoxCheck coTensor (boxMatrix 50 51 64) (boxMatrix 111 112 128) (boxMatrix 123 124 128) = true := by
  decide +kernel

theorem coCell52 : natBoxCheck coTensor (boxMatrix 51 52 64) (boxMatrix 55 56 64) (boxMatrix 123 124 128) = true := by
  decide +kernel

theorem CoPart2Proof {d h k : ℝ}
    (h0 : d ∈ Icc (25/32 : ℝ) (26/32))
    (h1 : h ∈ Icc (27/32 : ℝ) (28/32))
    (h2 : k ∈ Icc (30/32 : ℝ) (31/32)) :
    0 < coCommon d h k ∨ coBox d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  rcases le_total h (55/64 : ℝ) with s0|s0
  · rcases le_total k (61/64 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell37)) (by norm_num)
      · apply box_matrix_test 25 26 32 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
      · apply box_matrix_test 60 61 64 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total d (51/64 : ℝ) with s2|s2
      · rcases le_total k (123/128 : ℝ) with s3|s3
        · rcases le_total d (101/128 : ℝ) with s4|s4
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell38)) (by norm_num)
            · apply box_matrix_test 100 101 128 <;> norm_num <;> linarith only [a,s4]
            · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 122 123 128 <;> norm_num <;> linarith only [s1,s3]
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell39)) (by norm_num)
            · apply box_matrix_test 101 102 128 <;> norm_num <;> linarith only [s4,s2]
            · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 122 123 128 <;> norm_num <;> linarith only [s1,s3]
        · rcases le_total k (247/256 : ℝ) with s4|s4
          · rcases le_total d (101/128 : ℝ) with s5|s5
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell40)) (by norm_num)
              · apply box_matrix_test 100 101 128 <;> norm_num <;> linarith only [a,s5]
              · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 246 247 256 <;> norm_num <;> linarith only [s3,s4]
            · left
              unfold coCommon
              refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell41)) (by norm_num)
              · apply box_matrix_test 101 102 128 <;> norm_num <;> linarith only [s5,s2]
              · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
              · apply box_matrix_test 246 247 256 <;> norm_num <;> linarith only [s3,s4]
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell42)) (by norm_num)
            · apply box_matrix_test 50 51 64 <;> norm_num <;> linarith only [a,s2]
            · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
            · apply box_matrix_test 247 248 256 <;> norm_num <;> linarith only [s4,g]
      · left
        unfold coCommon
        refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell43)) (by norm_num)
        · apply box_matrix_test 51 52 64 <;> norm_num <;> linarith only [s2,b]
        · apply box_matrix_test 54 55 64 <;> norm_num <;> linarith only [c,s0]
        · apply box_matrix_test 61 62 64 <;> norm_num <;> linarith only [s1,g]
  · rcases le_total k (61/64 : ℝ) with s1|s1
    · left
      unfold coCommon
      refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell44)) (by norm_num)
      · apply box_matrix_test 25 26 32 <;> norm_num <;> linarith only [a,b]
      · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
      · apply box_matrix_test 60 61 64 <;> norm_num <;> linarith only [f,s1]
    · rcases le_total k (123/128 : ℝ) with s2|s2
      · rcases le_total d (51/64 : ℝ) with s3|s3
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell45)) (by norm_num)
          · apply box_matrix_test 50 51 64 <;> norm_num <;> linarith only [a,s3]
          · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 122 123 128 <;> norm_num <;> linarith only [s1,s2]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell46)) (by norm_num)
          · apply box_matrix_test 51 52 64 <;> norm_num <;> linarith only [s3,b]
          · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 122 123 128 <;> norm_num <;> linarith only [s1,s2]
      · rcases le_total d (51/64 : ℝ) with s3|s3
        · rcases le_total h (111/128 : ℝ) with s4|s4
          · rcases le_total k (247/256 : ℝ) with s5|s5
            · rcases le_total d (101/128 : ℝ) with s6|s6
              · right
                exact ⟨⟨by linarith only [a],by linarith only [s6]⟩,
                  ⟨by linarith only [s0],by linarith only [s4]⟩,⟨by linarith only [s2],by linarith only [s5]⟩⟩
              · left
                unfold coCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell47)) (by norm_num)
                · apply box_matrix_test 101 102 128 <;> norm_num <;> linarith only [s6,s3]
                · apply box_matrix_test 110 111 128 <;> norm_num <;> linarith only [s0,s4]
                · apply box_matrix_test 246 247 256 <;> norm_num <;> linarith only [s2,s5]
            · rcases le_total h (221/256 : ℝ) with s6|s6
              · rcases le_total h (441/512 : ℝ) with s7|s7
                · rcases le_total d (101/128 : ℝ) with s8|s8
                  · right
                    exact ⟨⟨by linarith only [a],by linarith only [s8]⟩,
                      ⟨by linarith only [s0],by linarith only [s7]⟩,⟨by linarith only [s5],by linarith only [g]⟩⟩
                  · left
                    unfold coCommon
                    refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell48)) (by norm_num)
                    · apply box_matrix_test 101 102 128 <;> norm_num <;> linarith only [s8,s3]
                    · apply box_matrix_test 440 441 512 <;> norm_num <;> linarith only [s0,s7]
                    · apply box_matrix_test 247 248 256 <;> norm_num <;> linarith only [s5,g]
                · left
                  unfold coCommon
                  refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell49)) (by norm_num)
                  · apply box_matrix_test 50 51 64 <;> norm_num <;> linarith only [a,s3]
                  · apply box_matrix_test 441 442 512 <;> norm_num <;> linarith only [s7,s6]
                  · apply box_matrix_test 247 248 256 <;> norm_num <;> linarith only [s5,g]
              · left
                unfold coCommon
                refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell50)) (by norm_num)
                · apply box_matrix_test 50 51 64 <;> norm_num <;> linarith only [a,s3]
                · apply box_matrix_test 221 222 256 <;> norm_num <;> linarith only [s6,s4]
                · apply box_matrix_test 247 248 256 <;> norm_num <;> linarith only [s5,g]
          · left
            unfold coCommon
            refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell51)) (by norm_num)
            · apply box_matrix_test 50 51 64 <;> norm_num <;> linarith only [a,s3]
            · apply box_matrix_test 111 112 128 <;> norm_num <;> linarith only [s4,e]
            · apply box_matrix_test 123 124 128 <;> norm_num <;> linarith only [s2,g]
        · left
          unfold coCommon
          refine div_pos (box_sound ?_ ?_ ?_ (natBox_valid coCell52)) (by norm_num)
          · apply box_matrix_test 51 52 64 <;> norm_num <;> linarith only [s3,b]
          · apply box_matrix_test 55 56 64 <;> norm_num <;> linarith only [s0,e]
          · apply box_matrix_test 123 124 128 <;> norm_num <;> linarith only [s2,g]

#print axioms coCell37
#print axioms coCell38
#print axioms coCell39
#print axioms coCell40
#print axioms coCell41
#print axioms coCell42
#print axioms coCell43
#print axioms coCell44
#print axioms coCell45
#print axioms coCell46
#print axioms coCell47
#print axioms coCell48
#print axioms coCell49
#print axioms coCell50
#print axioms coCell51
#print axioms coCell52
#print axioms CoPart2Proof

end
end MaisO51
