import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def outerShapeData : List BoxTerm :=
  [(-3125, 8, 8, 0),
   (-100000, 7, 4, 0),
   (150000, 6, 5, 0),
   (150000, 6, 4, 1),
   (-225000, 6, 4, 0),
   (363200, 6, 0, 0),
   (-245400, 5, 4, 0),
   (2400000, 5, 1, 0),
   (-1089600, 5, 0, 1),
   (-982800, 5, 0, 0),
   (-6250, 4, 4, 4),
   (-581600, 4, 3, 0),
   (5179200, 4, 2, 0),
   (-3600000, 4, 1, 1),
   (-5068800, 4, 1, 0),
   (-581600, 4, 0, 3),
   (5179200, 4, 0, 2),
   (-5068800, 4, 0, 1),
   (3795184, 4, 0, 0),
   (-1089600, 3, 1, 0),
   (-245400, 3, 0, 4),
   (2400000, 3, 0, 1),
   (-982800, 3, 0, 0),
   (150000, 2, 1, 4),
   (150000, 2, 0, 5),
   (-225000, 2, 0, 4),
   (363200, 2, 0, 0),
   (-100000, 1, 0, 4),
   (-3125, 0, 0, 8)]

def outerShape (d h k : ℝ) :=
  boxEval outerShapeData (boxPowers d) (boxPowers h) (boxPowers k) / 7200000

theorem outerShapeLeaf1_1 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 0 3 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem outerShapeLeaf1_2 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 0 3 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem outerShapeLeaf1_3 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 0 3 4) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem outerShapePos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (3/4))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < outerShape d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold outerShape
  refine div_pos ?_ (by norm_num : (0:ℝ) < 7200000)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ outerShapeLeaf1_1
    · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
    · apply box_matrix_test 0 3 4 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ outerShapeLeaf1_2
      · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
      · apply box_matrix_test 0 3 4 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ outerShapeLeaf1_3
      · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
      · apply box_matrix_test 0 3 4 <;> norm_num <;> linarith
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

theorem outerShapeLeaf2_1 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 7 8 8) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem outerShapeLeaf2_2 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 7 8 8) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem outerShapeLeaf2_3 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 7 8 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem outerShapeLeaf2_4 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 7 8 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem outerShapePos2 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (7/8 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < outerShape d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold outerShape
  refine div_pos ?_ (by norm_num : (0:ℝ) < 7200000)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ outerShapeLeaf2_1
    · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
    · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ outerShapeLeaf2_2
      · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
      · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
    · rcases le_total k (7/8 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ outerShapeLeaf2_3
        · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
        · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ outerShapeLeaf2_4
        · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith

theorem outerShapeLeaf3_1 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 0 3 4) = true := by
  decide +kernel

theorem outerShapePos3 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (0/1 : ℝ) (3/4)) :
    0 < outerShape d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold outerShape
  refine div_pos ?_ (by norm_num : (0:ℝ) < 7200000)
  refine box_sound ?_ ?_ ?_ outerShapeLeaf3_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 0 3 4 <;> norm_num <;> linarith

theorem outerShapeLeaf4_1 :
    boxCheck outerShapeData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem outerShapePos4 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (7/8 : ℝ) (1/1)) :
    0 < outerShape d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold outerShape
  refine div_pos ?_ (by norm_num : (0:ℝ) < 7200000)
  refine box_sound ?_ ?_ ?_ outerShapeLeaf4_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith

#print axioms outerShapeData
#print axioms outerShape
#print axioms outerShapeLeaf1_1
#print axioms outerShapeLeaf1_2
#print axioms outerShapeLeaf1_3
#print axioms outerShapePos1
#print axioms outerShapeLeaf2_1
#print axioms outerShapeLeaf2_2
#print axioms outerShapeLeaf2_3
#print axioms outerShapeLeaf2_4
#print axioms outerShapePos2
#print axioms outerShapeLeaf3_1
#print axioms outerShapePos3
#print axioms outerShapeLeaf4_1
#print axioms outerShapePos4

end
end MaisO51
