import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fwAffData : List BoxTerm :=
  [(-3125000, 6, 8, 0),
   (-42500000, 5, 4, 0),
   (375000000, 4, 5, 0),
   (-337500000, 4, 4, 0),
   (717849361, 4, 0, 0),
   (-503632165, 3, 4, 0),
   (2550000000, 3, 1, 0),
   (-2295000000, 3, 0, 0),
   (-4058114640, 2, 3, 0),
   (64839649500, 2, 2, 0),
   (-116711369100, 2, 1, 0),
   (56298570859, 2, 0, 0),
   (-217929900, 1, 1, 0),
   (196136910, 1, 0, 0),
   (72643300, 0, 0, 0)]

def fwAff (d h k : ℝ) :=
  boxEval fwAffData (boxPowers d) (boxPowers h) (boxPowers k) / 281250000000

theorem fwAffLeaf1_1 :
    boxCheck fwAffData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwAffPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fwAff d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwAff
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  refine box_sound ?_ ?_ ?_ fwAffLeaf1_1
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def fwComData : List BoxTerm :=
  [(-3125000, 6, 8, 0),
   (-1250000, 6, 4, 4),
   (-125000, 6, 0, 8),
   (75000000, 5, 4, 1),
   (-50000000, 5, 4, 0),
   (15000000, 5, 0, 5),
   (-62226433, 5, 0, 4),
   (-835622928, 5, 0, 3),
   (375000000, 4, 5, 0),
   (-405000000, 4, 4, 0),
   (75000000, 4, 1, 4),
   (-81000000, 4, 0, 4),
   (15217929900, 4, 0, 2),
   (-2533585980, 4, 0, 1),
   (844528660, 4, 0, 0),
   (-511132165, 3, 4, 0),
   (-4500000000, 3, 1, 1),
   (3000000000, 3, 1, 0),
   (-50000000, 3, 0, 4),
   (-23342273820, 3, 0, 1),
   (-419772618, 3, 0, 0),
   (-4178114640, 2, 3, 0),
   (67089649500, 2, 2, 0),
   (-116711369100, 2, 1, 0),
   (3000000000, 2, 0, 1),
   (66664594078, 2, 0, 0),
   (-667929900, 1, 1, 0),
   (-2098863090, 1, 0, 0),
   (222643300, 0, 0, 0)]

def fwCom (d h k : ℝ) :=
  boxEval fwComData (boxPowers d) (boxPowers h) (boxPowers k) / 281250000000

theorem fwComLeaf1_1 :
    boxCheck fwComData (boxMatrix 0 1 4) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwComLeaf1_2 :
    boxCheck fwComData (boxMatrix 1 2 4) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwComLeaf1_3 :
    boxCheck fwComData (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwComLeaf1_4 :
    boxCheck fwComData (boxMatrix 1 2 2) (boxMatrix 2 3 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwComLeaf1_5 :
    boxCheck fwComData (boxMatrix 1 2 2) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwComPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fwCom d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwCom
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  rcases le_total d (1/2 : ℝ) with s0|s0
  · rcases le_total d (1/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ fwComLeaf1_1
      · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ fwComLeaf1_2
      · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ fwComLeaf1_3
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ fwComLeaf1_4
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ fwComLeaf1_5
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def fwLowData : List BoxTerm :=
  [(-125, 6, 8, 0),
   (-300, 6, 4, 2),
   (200, 6, 4, 1),
   (-50, 6, 4, 0),
   (-180, 6, 0, 4),
   (240, 6, 0, 3),
   (-140, 6, 0, 2),
   (40, 6, 0, 1),
   (-5, 6, 0, 0),
   (600, 5, 4, 2),
   (-3200, 5, 4, 1),
   (1000, 5, 4, 0),
   (720, 5, 0, 4),
   (37500, 5, 0, 3),
   (-109034, 5, 0, 2),
   (107292, 5, 0, 1),
   (-35347, 5, 0, 0),
   (15000, 4, 5, 0),
   (-300, 4, 4, 2),
   (3000, 4, 4, 1),
   (-16200, 4, 4, 0),
   (18000, 4, 1, 2),
   (-12000, 4, 1, 1),
   (3000, 4, 1, 0),
   (-1080, 4, 0, 4),
   (-113940, 4, 0, 3),
   (808348, 4, 0, 2),
   (-1211512, 4, 0, 1),
   (538420, 4, 0, 0),
   (-20455, 3, 4, 0),
   (-36000, 3, 1, 2),
   (192000, 3, 1, 1),
   (-60000, 3, 1, 0),
   (720, 3, 0, 4),
   (114420, 3, 0, 3),
   (-1301034, 3, 0, 2),
   (2046920, 3, 0, 1),
   (-953426, 3, 0, 0),
   (-167280, 2, 3, 0),
   (2686500, 2, 2, 0),
   (18000, 2, 1, 2),
   (-180000, 2, 1, 1),
   (-4673700, 2, 1, 0),
   (-180, 2, 0, 4),
   (-38220, 2, 0, 3),
   (613860, 2, 0, 2),
   (-1062740, 2, 0, 1),
   (2789626, 2, 0, 0),
   (-27300, 1, 1, 0),
   (-12000, 1, 0, 2),
   (120000, 1, 0, 1),
   (-83430, 1, 0, 0),
   (9100, 0, 0, 0)]

def fwLow (d h k : ℝ) :=
  boxEval fwLowData (boxPowers d) (boxPowers h) (boxPowers k) / 11250000

theorem fwLowLeaf1_1 :
    boxCheck fwLowData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fwLowPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fwLow d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwLow
  refine div_pos ?_ (by norm_num : (0:ℝ) < 11250000)
  refine box_sound ?_ ?_ ?_ fwLowLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

#print axioms fwAffData
#print axioms fwAff
#print axioms fwAffLeaf1_1
#print axioms fwAffPos1
#print axioms fwComData
#print axioms fwCom
#print axioms fwComLeaf1_1
#print axioms fwComLeaf1_2
#print axioms fwComLeaf1_3
#print axioms fwComLeaf1_4
#print axioms fwComLeaf1_5
#print axioms fwComPos1
#print axioms fwLowData
#print axioms fwLow
#print axioms fwLowLeaf1_1
#print axioms fwLowPos1

end
end MaisO51
