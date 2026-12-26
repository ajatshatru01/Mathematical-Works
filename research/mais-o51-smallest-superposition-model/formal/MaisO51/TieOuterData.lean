import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def tieOuterData : List BoxTerm :=
  [(-2500, 8, 8, 0),
   (-100000, 7, 4, 0),
   (150000, 6, 5, 0),
   (150000, 6, 4, 1),
   (-240000, 6, 4, 0),
   (300000, 6, 0, 0),
   (-230000, 5, 4, 0),
   (3000000, 5, 1, 0),
   (-900000, 5, 0, 1),
   (-1680000, 5, 0, 0),
   (-5000, 4, 4, 4),
   (-780000, 4, 3, 0),
   (7500000, 4, 2, 0),
   (-4500000, 4, 1, 1),
   (-8400000, 4, 1, 0),
   (-780000, 4, 0, 3),
   (7500000, 4, 0, 2),
   (-8400000, 4, 0, 1),
   (7191027, 4, 0, 0),
   (-900000, 3, 1, 0),
   (-230000, 3, 0, 4),
   (3000000, 3, 0, 1),
   (-1680000, 3, 0, 0),
   (150000, 2, 1, 4),
   (150000, 2, 0, 5),
   (-240000, 2, 0, 4),
   (300000, 2, 0, 0),
   (-100000, 1, 0, 4),
   (-2500, 0, 0, 8)]

def tieOuter (d h k : ℝ) :=
  boxEval tieOuterData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500

theorem tieOuterLeaf1_1 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 0 77 100) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem tieOuterLeaf1_2 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 0 77 100) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem tieOuterLeaf1_3 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 0 77 100) (boxMatrix 12 13 16) = true := by
  decide +kernel

theorem tieOuterLeaf1_4 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 0 77 100) (boxMatrix 13 14 16) = true := by
  decide +kernel

theorem tieOuterLeaf1_5 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 0 77 100) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem tieOuterPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (77/100))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < tieOuter d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieOuter
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ tieOuterLeaf1_1
    · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
    · apply box_matrix_test 0 77 100 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ tieOuterLeaf1_2
      · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
      · apply box_matrix_test 0 77 100 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
    · rcases le_total k (7/8 : ℝ) with s2|s2
      · rcases le_total k (13/16 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ tieOuterLeaf1_3
          · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
          · apply box_matrix_test 0 77 100 <;> norm_num <;> linarith
          · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ?_ tieOuterLeaf1_4
          · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
          · apply box_matrix_test 0 77 100 <;> norm_num <;> linarith
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ tieOuterLeaf1_5
        · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
        · apply box_matrix_test 0 77 100 <;> norm_num <;> linarith
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith

theorem tieOuterLeaf2_1 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 41 50 50) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem tieOuterLeaf2_2 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 41 50 50) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem tieOuterLeaf2_3 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 41 50 50) (boxMatrix 12 13 16) = true := by
  decide +kernel

theorem tieOuterLeaf2_4 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 41 50 50) (boxMatrix 13 14 16) = true := by
  decide +kernel

theorem tieOuterLeaf2_5 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 41 50 50) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem tieOuterPos2 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (41/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < tieOuter d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieOuter
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ tieOuterLeaf2_1
    · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
    · apply box_matrix_test 41 50 50 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ tieOuterLeaf2_2
      · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
      · apply box_matrix_test 41 50 50 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
    · rcases le_total k (7/8 : ℝ) with s2|s2
      · rcases le_total k (13/16 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ tieOuterLeaf2_3
          · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
          · apply box_matrix_test 41 50 50 <;> norm_num <;> linarith
          · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ?_ tieOuterLeaf2_4
          · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
          · apply box_matrix_test 41 50 50 <;> norm_num <;> linarith
          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ tieOuterLeaf2_5
        · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
        · apply box_matrix_test 41 50 50 <;> norm_num <;> linarith
        · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith

theorem tieOuterLeaf3_1 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 77 82 100) (boxMatrix 0 77 100) = true := by
  decide +kernel

theorem tieOuterPos3 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (77/100 : ℝ) (41/50))
    (h2 : k ∈ Icc (0/1 : ℝ) (77/100)) :
    0 < tieOuter d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieOuter
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500)
  refine box_sound ?_ ?_ ?_ tieOuterLeaf3_1
  · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 77 100 <;> norm_num <;> linarith

theorem tieOuterLeaf4_1 :
    boxCheck tieOuterData (boxMatrix 19 20 20) (boxMatrix 77 82 100) (boxMatrix 41 50 50) = true := by
  decide +kernel

theorem tieOuterPos4 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (77/100 : ℝ) (41/50))
    (h2 : k ∈ Icc (41/50 : ℝ) (1/1)) :
    0 < tieOuter d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieOuter
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500)
  refine box_sound ?_ ?_ ?_ tieOuterLeaf4_1
  · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith
  · apply box_matrix_test 41 50 50 <;> norm_num <;> linarith

#print axioms tieOuterData
#print axioms tieOuter
#print axioms tieOuterLeaf1_1
#print axioms tieOuterLeaf1_2
#print axioms tieOuterLeaf1_3
#print axioms tieOuterLeaf1_4
#print axioms tieOuterLeaf1_5
#print axioms tieOuterPos1
#print axioms tieOuterLeaf2_1
#print axioms tieOuterLeaf2_2
#print axioms tieOuterLeaf2_3
#print axioms tieOuterLeaf2_4
#print axioms tieOuterLeaf2_5
#print axioms tieOuterPos2
#print axioms tieOuterLeaf3_1
#print axioms tieOuterPos3
#print axioms tieOuterLeaf4_1
#print axioms tieOuterPos4

end
end MaisO51
