import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def tieAffineData : List BoxTerm :=
  [(-250, 4, 8, 0),
   (-7000, 3, 4, 0),
   (15000, 2, 5, 0),
   (-12000, 2, 4, 0),
   (21000, 2, 0, 0),
   (-20000, 1, 4, 0),
   (210000, 1, 1, 0),
   (-168000, 1, 0, 0),
   (-60000, 0, 3, 0),
   (525000, 0, 2, 0),
   (-840000, 0, 1, 0),
   (386079, 0, 0, 0)]

def tieAffine (d h k : ℝ) :=
  boxEval tieAffineData (boxPowers d) (boxPowers h) (boxPowers k) / 1406250

theorem tieAffineLeaf1_1 :
    boxCheck tieAffineData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieAffinePos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < tieAffine d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieAffine
  refine div_pos ?_ (by norm_num : (0:ℝ) < 1406250)
  refine box_sound ?_ ?_ ?_ tieAffineLeaf1_1
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def tieMixedData : List BoxTerm :=
  [(-2500, 6, 8, 0),
   (-30000, 6, 4, 2),
   (20000, 6, 4, 1),
   (-5000, 6, 4, 0),
   (-90000, 6, 0, 4),
   (120000, 6, 0, 3),
   (-70000, 6, 0, 2),
   (20000, 6, 0, 1),
   (-2500, 6, 0, 0),
   (60000, 5, 4, 2),
   (-170000, 5, 4, 1),
   (50000, 5, 4, 0),
   (360000, 5, 0, 4),
   (40000, 5, 0, 3),
   (-2080000, 5, 0, 2),
   (2490000, 5, 0, 1),
   (-860000, 5, 0, 0),
   (150000, 4, 5, 0),
   (-30000, 4, 4, 2),
   (150000, 4, 4, 1),
   (-240000, 4, 4, 0),
   (900000, 4, 1, 2),
   (-600000, 4, 1, 1),
   (150000, 4, 1, 0),
   (-540000, 4, 0, 4),
   (-840000, 4, 0, 3),
   (10430000, 4, 0, 2),
   (-15650000, 4, 0, 1),
   (6660000, 4, 0, 0),
   (-230000, 3, 4, 0),
   (-1800000, 3, 1, 2),
   (5100000, 3, 1, 1),
   (-1500000, 3, 1, 0),
   (360000, 3, 0, 4),
   (1080000, 3, 0, 3),
   (-14940000, 3, 0, 2),
   (21940000, 3, 0, 1),
   (-10180000, 3, 0, 0),
   (-780000, 2, 3, 0),
   (7500000, 2, 2, 0),
   (900000, 2, 1, 2),
   (-4500000, 2, 1, 1),
   (-8400000, 2, 1, 0),
   (-90000, 2, 0, 4),
   (-400000, 2, 0, 3),
   (7260000, 2, 0, 2),
   (-11800000, 2, 0, 1),
   (10191027, 2, 0, 0),
   (-900000, 1, 1, 0),
   (-600000, 1, 0, 2),
   (3000000, 1, 0, 1),
   (-1680000, 1, 0, 0),
   (300000, 0, 0, 0)]

def tieMixed (d h k : ℝ) :=
  boxEval tieMixedData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500

theorem tieMixedLeaf1_1 :
    boxCheck tieMixedData (boxMatrix 0 1 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieMixedLeaf1_2 :
    boxCheck tieMixedData (boxMatrix 0 1 2) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieMixedLeaf1_3 :
    boxCheck tieMixedData (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieMixedLeaf1_4 :
    boxCheck tieMixedData (boxMatrix 1 2 2) (boxMatrix 2 3 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieMixedLeaf1_5 :
    boxCheck tieMixedData (boxMatrix 2 3 4) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieMixedLeaf1_6 :
    boxCheck tieMixedData (boxMatrix 3 4 4) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieMixedPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < tieMixed d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieMixed
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500)
  rcases le_total d (1/2 : ℝ) with s0|s0
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ tieMixedLeaf1_1
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ tieMixedLeaf1_2
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ tieMixedLeaf1_3
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ tieMixedLeaf1_4
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · rcases le_total d (3/4 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ tieMixedLeaf1_5
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
          · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ?_ tieMixedLeaf1_6
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
          · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms tieAffineData
#print axioms tieAffine
#print axioms tieAffineLeaf1_1
#print axioms tieAffinePos1
#print axioms tieMixedData
#print axioms tieMixed
#print axioms tieMixedLeaf1_1
#print axioms tieMixedLeaf1_2
#print axioms tieMixedLeaf1_3
#print axioms tieMixedLeaf1_4
#print axioms tieMixedLeaf1_5
#print axioms tieMixedLeaf1_6
#print axioms tieMixedPos1

end
end MaisO51
