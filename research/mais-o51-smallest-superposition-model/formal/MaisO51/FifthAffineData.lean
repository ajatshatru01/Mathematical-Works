import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fifthAffineData : List BoxTerm :=
  [(-640000000, 6, 8, 0),
   (-5120000000, 5, 4, 0),
   (19200000000, 4, 5, 0),
   (-11520000000, 4, 4, 0),
   (15367108768, 4, 0, 0),
   (-25603554384, 3, 4, 0),
   (76800000000, 3, 1, 0),
   (-46080000000, 3, 0, 0),
   (-12803554384, 2, 3, 0),
   (96066644700, 2, 2, 0),
   (-115279973640, 2, 1, 0),
   (36998876075, 2, 0, 0),
   (-53315760, 1, 1, 0),
   (31989456, 1, 0, 0),
   (17771920, 0, 0, 0)]

def fifthAffine (d h k : ℝ) :=
  boxEval fifthAffineData (boxPowers d) (boxPowers h) (boxPowers k) / 225000000000

theorem fifthAffineLeaf1_1 :
    boxCheck fifthAffineData (boxMatrix 0 1 5) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf1_2 :
    boxCheck fifthAffineData (boxMatrix 0 1 5) (boxMatrix 4 5 8) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf1_3 :
    boxCheck fifthAffineData (boxMatrix 0 1 10) (boxMatrix 5 6 8) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf1_4 :
    boxCheck fifthAffineData (boxMatrix 1 2 10) (boxMatrix 20 21 32) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf1_5 :
    boxCheck fifthAffineData (boxMatrix 1 2 10) (boxMatrix 21 22 32) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf1_6 :
    boxCheck fifthAffineData (boxMatrix 1 2 10) (boxMatrix 11 12 16) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf1_7 :
    boxCheck fifthAffineData (boxMatrix 0 1 5) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffinePos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/5))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthAffine d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthAffine
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000000000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_1
    · apply box_matrix_test 0 1 5 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (3/4 : ℝ) with s1|s1
    · rcases le_total h (5/8 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_2
        · apply box_matrix_test 0 1 5 <;> norm_num <;> linarith
        · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · rcases le_total d (1/10 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_3
          · apply box_matrix_test 0 1 10 <;> norm_num <;> linarith
          · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
          · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
        · rcases le_total h (11/16 : ℝ) with s4|s4
          · rcases le_total h (21/32 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_4
              · apply box_matrix_test 1 2 10 <;> norm_num <;> linarith
              · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith
              · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_5
              · apply box_matrix_test 1 2 10 <;> norm_num <;> linarith
              · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith
              · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
          · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_6
            · apply box_matrix_test 1 2 10 <;> norm_num <;> linarith
            · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith
            · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ fifthAffineLeaf1_7
      · apply box_matrix_test 0 1 5 <;> norm_num <;> linarith
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

theorem fifthAffineLeaf2_1 :
    boxCheck fifthAffineData (boxMatrix 21 100 100) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_2 :
    boxCheck fifthAffineData (boxMatrix 42 121 200) (boxMatrix 8 9 16) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_3 :
    boxCheck fifthAffineData (boxMatrix 84 163 400) (boxMatrix 18 19 32) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_4 :
    boxCheck fifthAffineData (boxMatrix 84 163 400) (boxMatrix 19 20 32) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_5 :
    boxCheck fifthAffineData (boxMatrix 163 242 400) (boxMatrix 9 10 16) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_6 :
    boxCheck fifthAffineData (boxMatrix 121 200 200) (boxMatrix 4 5 8) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_7 :
    boxCheck fifthAffineData (boxMatrix 21 100 100) (boxMatrix 5 6 8) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffineLeaf2_8 :
    boxCheck fifthAffineData (boxMatrix 21 100 100) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffinePos2 {d h k : ℝ}
    (h0 : d ∈ Icc (21/100 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthAffine d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthAffine
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000000000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_1
    · apply box_matrix_test 21 100 100 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (3/4 : ℝ) with s1|s1
    · rcases le_total h (5/8 : ℝ) with s2|s2
      · rcases le_total d (121/200 : ℝ) with s3|s3
        · rcases le_total h (9/16 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_2
            · apply box_matrix_test 42 121 200 <;> norm_num <;> linarith
            · apply box_matrix_test 8 9 16 <;> norm_num <;> linarith
            · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
          · rcases le_total d (163/400 : ℝ) with s5|s5
            · rcases le_total h (19/32 : ℝ) with s6|s6
              · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_3
                · apply box_matrix_test 84 163 400 <;> norm_num <;> linarith
                · apply box_matrix_test 18 19 32 <;> norm_num <;> linarith
                · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
              · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_4
                · apply box_matrix_test 84 163 400 <;> norm_num <;> linarith
                · apply box_matrix_test 19 20 32 <;> norm_num <;> linarith
                · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_5
              · apply box_matrix_test 163 242 400 <;> norm_num <;> linarith
              · apply box_matrix_test 9 10 16 <;> norm_num <;> linarith
              · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_6
          · apply box_matrix_test 121 200 200 <;> norm_num <;> linarith
          · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
          · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_7
        · apply box_matrix_test 21 100 100 <;> norm_num <;> linarith
        · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ fifthAffineLeaf2_8
      · apply box_matrix_test 21 100 100 <;> norm_num <;> linarith
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

theorem fifthAffineLeaf3_1 :
    boxCheck fifthAffineData (boxMatrix 20 21 100) (boxMatrix 0 61 100) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffinePos3 {d h k : ℝ}
    (h0 : d ∈ Icc (1/5 : ℝ) (21/100))
    (h1 : h ∈ Icc (0/1 : ℝ) (61/100))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthAffine d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthAffine
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000000000)
  refine box_sound ?_ ?_ ?_ fifthAffineLeaf3_1
  · apply box_matrix_test 20 21 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 61 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

theorem fifthAffineLeaf4_1 :
    boxCheck fifthAffineData (boxMatrix 20 21 100) (boxMatrix 16 25 25) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthAffinePos4 {d h k : ℝ}
    (h0 : d ∈ Icc (1/5 : ℝ) (21/100))
    (h1 : h ∈ Icc (16/25 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthAffine d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthAffine
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000000000)
  refine box_sound ?_ ?_ ?_ fifthAffineLeaf4_1
  · apply box_matrix_test 20 21 100 <;> norm_num <;> linarith
  · apply box_matrix_test 16 25 25 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms fifthAffineData
#print axioms fifthAffine
#print axioms fifthAffineLeaf1_1
#print axioms fifthAffineLeaf1_2
#print axioms fifthAffineLeaf1_3
#print axioms fifthAffineLeaf1_4
#print axioms fifthAffineLeaf1_5
#print axioms fifthAffineLeaf1_6
#print axioms fifthAffineLeaf1_7
#print axioms fifthAffinePos1
#print axioms fifthAffineLeaf2_1
#print axioms fifthAffineLeaf2_2
#print axioms fifthAffineLeaf2_3
#print axioms fifthAffineLeaf2_4
#print axioms fifthAffineLeaf2_5
#print axioms fifthAffineLeaf2_6
#print axioms fifthAffineLeaf2_7
#print axioms fifthAffineLeaf2_8
#print axioms fifthAffinePos2
#print axioms fifthAffineLeaf3_1
#print axioms fifthAffinePos3
#print axioms fifthAffineLeaf4_1
#print axioms fifthAffinePos4

end
end MaisO51
