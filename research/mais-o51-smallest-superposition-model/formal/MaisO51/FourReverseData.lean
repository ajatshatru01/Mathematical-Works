import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def rvAffData : List BoxTerm :=
  [(-125000, 6, 8, 0),
   (-42500000, 5, 4, 0),
   (15000000, 4, 5, 0),
   (-13500000, 4, 4, 0),
   (189246805, 4, 0, 0),
   (-54726433, 3, 4, 0),
   (2550000000, 3, 1, 0),
   (-2295000000, 3, 0, 0),
   (-715622928, 2, 3, 0),
   (12967929900, 2, 2, 0),
   (-23342273820, 2, 1, 0),
   (13634477983, 2, 0, 0),
   (-2083585980, 1, 1, 0),
   (1875227382, 1, 0, 0),
   (694528660, 0, 0, 0)]

def rvAff (d h k : ℝ) :=
  boxEval rvAffData (boxPowers d) (boxPowers h) (boxPowers k) / 11250000000

theorem rvAffLeaf1_1 :
    boxCheck rvAffData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem rvAffPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < rvAff d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold rvAff
  refine div_pos ?_ (by norm_num : (0:ℝ) < 11250000000)
  refine box_sound ?_ ?_ ?_ rvAffLeaf1_1
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def rvComData : List BoxTerm :=
  [(-125000, 6, 8, 0),
   (-1250000, 6, 4, 4),
   (-3125000, 6, 0, 8),
   (75000000, 5, 4, 1),
   (-50000000, 5, 4, 0),
   (375000000, 5, 0, 5),
   (-511132165, 5, 0, 4),
   (-4178114640, 5, 0, 3),
   (15000000, 4, 5, 0),
   (-81000000, 4, 4, 0),
   (75000000, 4, 1, 4),
   (-405000000, 4, 0, 4),
   (67089649500, 4, 0, 2),
   (-667929900, 4, 0, 1),
   (222643300, 4, 0, 0),
   (-62226433, 3, 4, 0),
   (-4500000000, 3, 1, 1),
   (3000000000, 3, 1, 0),
   (-50000000, 3, 0, 4),
   (-116711369100, 3, 0, 1),
   (-2098863090, 3, 0, 0),
   (-835622928, 2, 3, 0),
   (15217929900, 2, 2, 0),
   (-23342273820, 2, 1, 0),
   (3000000000, 2, 0, 1),
   (66664594078, 2, 0, 0),
   (-2533585980, 1, 1, 0),
   (-419772618, 1, 0, 0),
   (844528660, 0, 0, 0)]

def rvCom (d h k : ℝ) :=
  boxEval rvComData (boxPowers d) (boxPowers h) (boxPowers k) / 11250000000

theorem rvComLeaf1_1 :
    boxCheck rvComData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem rvComLeaf1_2 :
    boxCheck rvComData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem rvComLeaf1_3 :
    boxCheck rvComData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem rvComPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < rvCom d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold rvCom
  refine div_pos ?_ (by norm_num : (0:ℝ) < 11250000000)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ rvComLeaf1_1
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ rvComLeaf1_2
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ rvComLeaf1_3
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

def rvMixData : List BoxTerm :=
  [(-125000, 6, 8, 0),
   (-7500000, 6, 4, 2),
   (5000000, 6, 4, 1),
   (-1250000, 6, 4, 0),
   (-112500000, 6, 0, 4),
   (150000000, 6, 0, 3),
   (-87500000, 6, 0, 2),
   (25000000, 6, 0, 1),
   (-3125000, 6, 0, 0),
   (15000000, 5, 4, 2),
   (-80000000, 5, 4, 1),
   (25000000, 5, 4, 0),
   (450000000, 5, 0, 4),
   (2522643300, 5, 0, 3),
   (-11676136910, 5, 0, 2),
   (12678872580, 5, 0, 1),
   (-4314246805, 5, 0, 0),
   (15000000, 4, 5, 0),
   (-7500000, 4, 4, 2),
   (75000000, 4, 4, 1),
   (-81000000, 4, 4, 0),
   (450000000, 4, 1, 2),
   (-300000000, 4, 1, 1),
   (75000000, 4, 1, 0),
   (-675000000, 4, 0, 4),
   (-8467929900, 4, 0, 3),
   (88274423320, 4, 0, 2),
   (-144595241680, 4, 0, 1),
   (66239362900, 4, 0, 0),
   (-62226433, 3, 4, 0),
   (-900000000, 3, 1, 2),
   (4800000000, 3, 1, 1),
   (-1500000000, 3, 1, 0),
   (450000000, 3, 0, 4),
   (8767929900, 3, 0, 3),
   (-141470435910, 3, 0, 2),
   (248802738200, 3, 0, 1),
   (-118860232190, 3, 0, 0),
   (-835622928, 2, 3, 0),
   (15217929900, 2, 2, 0),
   (450000000, 2, 1, 2),
   (-4500000000, 2, 1, 1),
   (-23342273820, 2, 1, 0),
   (-112500000, 2, 0, 4),
   (-2972643300, 2, 0, 3),
   (65259649500, 2, 0, 2),
   (-119911369100, 2, 0, 1),
   (69664594078, 2, 0, 0),
   (-2533585980, 1, 1, 0),
   (-300000000, 1, 0, 2),
   (3000000000, 1, 0, 1),
   (-419772618, 1, 0, 0),
   (844528660, 0, 0, 0)]

def rvMix (d h k : ℝ) :=
  boxEval rvMixData (boxPowers d) (boxPowers h) (boxPowers k) / 11250000000

theorem rvMixLeaf1_1 :
    boxCheck rvMixData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem rvMixPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < rvMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold rvMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 11250000000)
  refine box_sound ?_ ?_ ?_ rvMixLeaf1_1
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms rvAffData
#print axioms rvAff
#print axioms rvAffLeaf1_1
#print axioms rvAffPos1
#print axioms rvComData
#print axioms rvCom
#print axioms rvComLeaf1_1
#print axioms rvComLeaf1_2
#print axioms rvComLeaf1_3
#print axioms rvComPos1
#print axioms rvMixData
#print axioms rvMix
#print axioms rvMixLeaf1_1
#print axioms rvMixPos1

end
end MaisO51
