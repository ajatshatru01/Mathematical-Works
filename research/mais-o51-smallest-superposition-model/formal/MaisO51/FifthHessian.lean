import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fifthDDData : List BoxTerm :=
  [(61440000000, 5, 7, 0),
   (-48000000000, 4, 8, 0),
   (204800000000, 4, 3, 0),
   (-1024000000000, 3, 4, 0),
   (368640000000, 3, 3, 0),
   (576000000000, 2, 5, 0),
   (-345600000000, 2, 4, 0),
   (682694784, 2, 3, 1),
   (614485305216, 2, 3, 0),
   (1706736960, 2, 0, 1),
   (213263040, 2, 0, 0),
   (-426684240, 1, 4, 1),
   (-384053315760, 1, 4, 0),
   (341347392, 1, 2, 1),
   (153642652608, 1, 2, 0),
   (-4266842400, 1, 1, 1),
   (383466842400, 1, 1, 0),
   (2560105440, 1, 0, 1),
   (-230080105440, 1, 0, 0),
   (-142228080, 0, 3, 1),
   (-64017771920, 0, 3, 0),
   (2666776500, 0, 2, 1),
   (480333223500, 0, 2, 0),
   (-3200131800, 0, 1, 1),
   (-576399868200, 0, 1, 0),
   (2408988105, 0, 0, 1),
   (185101011895, 0, 0, 0)]

def fifthDD (d h k : ℝ) :=
  boxEval fifthDDData (boxPowers d) (boxPowers h) (boxPowers k) / 562500000000

theorem fifthDDLeaf1_1 :
    boxCheck fifthDDData (boxMatrix 20 21 100) (boxMatrix 61 64 100) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthDDPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (1/5 : ℝ) (21/100))
    (h1 : h ∈ Icc (61/100 : ℝ) (16/25))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthDD d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthDD
  refine div_pos ?_ (by norm_num : (0:ℝ) < 562500000000)
  refine box_sound ?_ ?_ ?_ fifthDDLeaf1_1
  · apply box_matrix_test 20 21 100 <;> norm_num <;> linarith
  · apply box_matrix_test 61 64 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def fifthHHData : List BoxTerm :=
  [(-8960000000, 6, 6, 0),
   (9600000000, 5, 7, 0),
   (-15360000000, 5, 2, 0),
   (128000000000, 4, 3, 0),
   (-34560000000, 4, 2, 0),
   (-120000000000, 3, 4, 0),
   (57600000000, 3, 3, 0),
   (-85336848, 3, 2, 1),
   (-76810663152, 3, 2, 0),
   (106671060, 2, 3, 1),
   (96013328940, 2, 3, 0),
   (-42668424, 2, 1, 1),
   (-19205331576, 2, 1, 0),
   (266677650, 2, 0, 1),
   (-23966677650, 2, 0, 0),
   (53335530, 1, 2, 1),
   (24006664470, 1, 2, 0),
   (-666694125, 1, 1, 1),
   (-120083305875, 1, 1, 0),
   (400016475, 1, 0, 1),
   (72049983525, 1, 0, 0),
   (133338825, 0, 0, 1),
   (16661175, 0, 0, 0)]

def fifthHH (d h k : ℝ) :=
  boxEval fifthHHData (boxPowers d) (boxPowers h) (boxPowers k) / 56250000000

theorem fifthHHLeaf1_1 :
    boxCheck fifthHHData (boxMatrix 20 21 100) (boxMatrix 61 64 100) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthHHPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (1/5 : ℝ) (21/100))
    (h1 : h ∈ Icc (61/100 : ℝ) (16/25))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthHH d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthHH
  refine div_pos ?_ (by norm_num : (0:ℝ) < 56250000000)
  refine box_sound ?_ ?_ ?_ fifthHHLeaf1_1
  · apply box_matrix_test 20 21 100 <;> norm_num <;> linarith
  · apply box_matrix_test 61 64 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def fifthCrossData : List BoxTerm :=
  [(-1920000000, 5, 7, 0),
   (-6400000000, 4, 3, 0),
   (24000000000, 3, 4, 0),
   (-11520000000, 3, 3, 0),
   (-21334212, 2, 3, 1),
   (-19202665788, 2, 3, 0),
   (14400000000, 2, 0, 0),
   (-10667106, 1, 2, 1),
   (-4801332894, 1, 2, 0),
   (133338825, 1, 1, 1),
   (24016661175, 1, 1, 0),
   (-80003295, 1, 0, 1),
   (-14409996705, 1, 0, 0),
   (-26667765, 0, 0, 1),
   (-3332235, 0, 0, 0)]

def fifthCross (d h k : ℝ) :=
  boxEval fifthCrossData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500000

theorem fifthCrossLeaf1_1 :
    boxCheck fifthCrossData (boxMatrix 20 21 100) (boxMatrix 61 64 100) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthCrossPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (1/5 : ℝ) (21/100))
    (h1 : h ∈ Icc (61/100 : ℝ) (16/25))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthCross d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthCross
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500000)
  refine box_sound ?_ ?_ ?_ fifthCrossLeaf1_1
  · apply box_matrix_test 20 21 100 <;> norm_num <;> linarith
  · apply box_matrix_test 61 64 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def fifthUpperData : List BoxTerm :=
  [(-320, 6, 8, 0),
   (-2560, 5, 4, 0),
   (9600, 4, 5, 0),
   (-5760, 4, 4, 0),
   (7712, 4, 0, 0),
   (-12816, 3, 4, 0),
   (38400, 3, 1, 0),
   (-23040, 3, 0, 0),
   (-6416, 2, 3, 0),
   (48300, 2, 2, 0),
   (-57960, 2, 1, 0),
   (18655, 2, 0, 0),
   (-240, 1, 1, 0),
   (144, 1, 0, 0),
   (80, 0, 0, 0)]

def fifthUpper (d h k : ℝ) :=
  boxEval fifthUpperData (boxPowers d) (boxPowers h) (boxPowers k) / 112500

theorem fifthUpperLeaf1_1 :
    boxCheck fifthUpperData (boxMatrix 20 21 100) (boxMatrix 61 64 100) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthUpperPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (1/5 : ℝ) (21/100))
    (h1 : h ∈ Icc (61/100 : ℝ) (16/25))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthUpper d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthUpper
  refine div_pos ?_ (by norm_num : (0:ℝ) < 112500)
  refine box_sound ?_ ?_ ?_ fifthUpperLeaf1_1
  · apply box_matrix_test 20 21 100 <;> norm_num <;> linarith
  · apply box_matrix_test 61 64 100 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms fifthDDData
#print axioms fifthDD
#print axioms fifthDDLeaf1_1
#print axioms fifthDDPos1
#print axioms fifthHHData
#print axioms fifthHH
#print axioms fifthHHLeaf1_1
#print axioms fifthHHPos1
#print axioms fifthCrossData
#print axioms fifthCross
#print axioms fifthCrossLeaf1_1
#print axioms fifthCrossPos1
#print axioms fifthUpperData
#print axioms fifthUpper
#print axioms fifthUpperLeaf1_1
#print axioms fifthUpperPos1

end
end MaisO51
