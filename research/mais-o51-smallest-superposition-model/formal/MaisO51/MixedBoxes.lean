import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def mixedShapeData : List BoxTerm :=
  [(-3125, 6, 8, 0),
   (-37500, 6, 4, 2),
   (25000, 6, 4, 1),
   (-6250, 6, 4, 0),
   (-112500, 6, 0, 4),
   (150000, 6, 0, 3),
   (-87500, 6, 0, 2),
   (25000, 6, 0, 1),
   (-3125, 6, 0, 0),
   (75000, 5, 4, 2),
   (-175000, 5, 4, 1),
   (50000, 5, 4, 0),
   (450000, 5, 0, 4),
   (-186800, 5, 0, 3),
   (-1542200, 5, 0, 2),
   (1951400, 5, 0, 1),
   (-677000, 5, 0, 0),
   (150000, 4, 5, 0),
   (-37500, 4, 4, 2),
   (150000, 4, 4, 1),
   (-225000, 4, 4, 0),
   (900000, 4, 1, 2),
   (-600000, 4, 1, 1),
   (150000, 4, 1, 0),
   (-675000, 4, 0, 4),
   (-339600, 4, 0, 3),
   (7176100, 4, 0, 2),
   (-10345200, 4, 0, 1),
   (4227800, 4, 0, 0),
   (-245400, 3, 4, 0),
   (-1800000, 3, 1, 2),
   (4200000, 3, 1, 1),
   (-1200000, 3, 1, 0),
   (450000, 3, 0, 4),
   (639600, 3, 0, 3),
   (-9975600, 3, 0, 2),
   (13837600, 3, 0, 1),
   (-6151600, 3, 0, 0),
   (-581600, 2, 3, 0),
   (5179200, 2, 2, 0),
   (900000, 2, 1, 2),
   (-3600000, 2, 1, 1),
   (-5068800, 2, 1, 0),
   (-112500, 2, 0, 4),
   (-263200, 2, 0, 3),
   (5029200, 2, 0, 2),
   (-7868800, 2, 0, 1),
   (6195184, 2, 0, 0),
   (-1089600, 1, 1, 0),
   (-600000, 1, 0, 2),
   (2400000, 1, 0, 1),
   (-982800, 1, 0, 0),
   (363200, 0, 0, 0)]

def mixedShape (d h k : ℝ) :=
  boxEval mixedShapeData (boxPowers d) (boxPowers h) (boxPowers k) / 7200000

theorem mixedShapeLeaf1_1 :
    boxCheck mixedShapeData (boxMatrix 0 1 2) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem mixedShapeLeaf1_2 :
    boxCheck mixedShapeData (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem mixedShapeLeaf1_3 :
    boxCheck mixedShapeData (boxMatrix 1 2 2) (boxMatrix 2 3 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem mixedShapeLeaf1_4 :
    boxCheck mixedShapeData (boxMatrix 1 2 2) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem mixedShapePos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < mixedShape d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold mixedShape
  refine div_pos ?_ (by norm_num : (0:ℝ) < 7200000)
  rcases le_total d (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ mixedShapeLeaf1_1
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ mixedShapeLeaf1_2
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ mixedShapeLeaf1_3
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ mixedShapeLeaf1_4
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms mixedShapeData
#print axioms mixedShape
#print axioms mixedShapeLeaf1_1
#print axioms mixedShapeLeaf1_2
#print axioms mixedShapeLeaf1_3
#print axioms mixedShapeLeaf1_4
#print axioms mixedShapePos1

end
end MaisO51
