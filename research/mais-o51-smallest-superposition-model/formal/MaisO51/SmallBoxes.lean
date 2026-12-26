import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def smallShapeData : List BoxTerm :=
  [(-3125, 6, 8, 0),
   (-6250, 6, 4, 4),
   (-3125, 6, 0, 8),
   (150000, 5, 4, 1),
   (-100000, 5, 4, 0),
   (150000, 5, 0, 5),
   (-245400, 5, 0, 4),
   (-581600, 5, 0, 3),
   (150000, 4, 5, 0),
   (-225000, 4, 4, 0),
   (150000, 4, 1, 4),
   (-225000, 4, 0, 4),
   (5179200, 4, 0, 2),
   (-1089600, 4, 0, 1),
   (363200, 4, 0, 0),
   (-245400, 3, 4, 0),
   (-3600000, 3, 1, 1),
   (2400000, 3, 1, 0),
   (-100000, 3, 0, 4),
   (-5068800, 3, 0, 1),
   (-982800, 3, 0, 0),
   (-581600, 2, 3, 0),
   (5179200, 2, 2, 0),
   (-5068800, 2, 1, 0),
   (2400000, 2, 0, 1),
   (3795184, 2, 0, 0),
   (-1089600, 1, 1, 0),
   (-982800, 1, 0, 0),
   (363200, 0, 0, 0)]

def smallShape (d h k : ℝ) :=
  boxEval smallShapeData (boxPowers d) (boxPowers h) (boxPowers k) / 7200000

theorem smallShapeLeaf1_1 :
    boxCheck smallShapeData (boxMatrix 0 9 10) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem smallShapeLeaf1_2 :
    boxCheck smallShapeData (boxMatrix 0 9 20) (boxMatrix 1 2 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem smallShapeLeaf1_3 :
    boxCheck smallShapeData (boxMatrix 9 18 20) (boxMatrix 1 2 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem smallShapeLeaf1_4 :
    boxCheck smallShapeData (boxMatrix 0 9 10) (boxMatrix 2 3 4) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem smallShapeLeaf1_5 :
    boxCheck smallShapeData (boxMatrix 0 9 10) (boxMatrix 3 4 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem smallShapeLeaf1_6 :
    boxCheck smallShapeData (boxMatrix 0 9 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem smallShapeLeaf1_7 :
    boxCheck smallShapeData (boxMatrix 0 9 10) (boxMatrix 6 7 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem smallShapeLeaf1_8 :
    boxCheck smallShapeData (boxMatrix 0 9 20) (boxMatrix 7 8 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem smallShapeLeaf1_9 :
    boxCheck smallShapeData (boxMatrix 9 18 20) (boxMatrix 7 8 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem smallShapePos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (9/10))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < smallShape d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold smallShape
  refine div_pos ?_ (by norm_num : (0:ℝ) < 7200000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_1
    · apply box_matrix_test 0 9 10 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total k (1/2 : ℝ) with s1|s1
    · rcases le_total d (9/20 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_2
        · apply box_matrix_test 0 9 20 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_3
        · apply box_matrix_test 9 18 20 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_4
        · apply box_matrix_test 0 9 10 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · rcases le_total k (3/4 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_5
          · apply box_matrix_test 0 9 10 <;> norm_num <;> linarith
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · rcases le_total h (7/8 : ℝ) with s4|s4
          · rcases le_total k (7/8 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_6
              · apply box_matrix_test 0 9 10 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_7
              · apply box_matrix_test 0 9 10 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
          · rcases le_total d (9/20 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_8
              · apply box_matrix_test 0 9 20 <;> norm_num <;> linarith
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ smallShapeLeaf1_9
              · apply box_matrix_test 9 18 20 <;> norm_num <;> linarith
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

#print axioms smallShapeData
#print axioms smallShape
#print axioms smallShapeLeaf1_1
#print axioms smallShapeLeaf1_2
#print axioms smallShapeLeaf1_3
#print axioms smallShapeLeaf1_4
#print axioms smallShapeLeaf1_5
#print axioms smallShapeLeaf1_6
#print axioms smallShapeLeaf1_7
#print axioms smallShapeLeaf1_8
#print axioms smallShapeLeaf1_9
#print axioms smallShapePos1

end
end MaisO51
