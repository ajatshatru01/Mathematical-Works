import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fuXXData : List BoxTerm :=
  [(-46875000, 4, 8, 0),
   (-112500000, 4, 4, 2),
   (75000000, 4, 4, 1),
   (-18750000, 4, 4, 0),
   (-67500000, 4, 0, 4),
   (90000000, 4, 0, 3),
   (-52500000, 4, 0, 2),
   (15000000, 4, 0, 1),
   (-1875000, 4, 0, 0),
   (150000000, 3, 4, 2),
   (-800000000, 3, 4, 1),
   (250000000, 3, 4, 0),
   (180000000, 3, 0, 4),
   (9365286600, 3, 0, 3),
   (-27232273820, 3, 0, 2),
   (26797745160, 3, 0, 1),
   (-8828493610, 3, 0, 0),
   (2250000000, 2, 5, 0),
   (-45000000, 2, 4, 2),
   (450000000, 2, 4, 1),
   (-2430000000, 2, 4, 0),
   (2700000000, 2, 1, 2),
   (-1800000000, 2, 1, 1),
   (450000000, 2, 1, 0),
   (-162000000, 2, 0, 4),
   (-17073515880, 2, 0, 3),
   (121133307984, 2, 0, 2),
   (-181554290016, 2, 0, 1),
   (80687235480, 2, 0, 0),
   (-1533396495, 1, 4, 0),
   (-2700000000, 1, 1, 2),
   (14400000000, 1, 1, 1),
   (-4500000000, 1, 1, 0),
   (54000000, 1, 0, 4),
   (8572757940, 1, 0, 3),
   (-97482261546, 1, 0, 2),
   (153361642920, 1, 0, 1),
   (-71436139314, 1, 0, 0),
   (-4178114640, 0, 3, 0),
   (67089649500, 0, 2, 0),
   (450000000, 0, 1, 2),
   (-4500000000, 0, 1, 1),
   (-116711369100, 0, 1, 0),
   (-4500000, 0, 0, 4),
   (-954528660, 0, 0, 3),
   (15331929900, 0, 0, 2),
   (-26542273820, 0, 0, 1),
   (69130219078, 0, 0, 0)]

def fuXX (d h k : ℝ) :=
  boxEval fuXXData (boxPowers d) (boxPowers h) (boxPowers k) / 140625000000

theorem fuXXLeaf1_1 :
    boxCheck fuXXData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuXXPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuXX d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuXX
  refine div_pos ?_ (by norm_num : (0:ℝ) < 140625000000)
  refine box_sound ?_ ?_ ?_ fuXXLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuYYData : List BoxTerm :=
  [(-8750000, 6, 6, 0),
   (-4500000, 6, 2, 2),
   (3000000, 6, 2, 1),
   (-750000, 6, 2, 0),
   (9000000, 5, 2, 2),
   (-48000000, 5, 2, 1),
   (15000000, 5, 2, 0),
   (375000000, 4, 3, 0),
   (-4500000, 4, 2, 2),
   (45000000, 4, 2, 1),
   (-243000000, 4, 2, 0),
   (-306679299, 3, 2, 0),
   (-1253434392, 2, 1, 0),
   (6708964950, 2, 0, 0),
   (-2109375000, 0, 0, 0)]

def fuYY (d h k : ℝ) :=
  boxEval fuYYData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500000

theorem fuYYLeaf1_1 :
    boxCheck fuYYData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuYYPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuYY d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuYY
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500000)
  refine box_sound ?_ ?_ ?_ fuYYLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuZZData : List BoxTerm :=
  [(-3750000, 6, 4, 0),
   (-13500000, 6, 0, 2),
   (9000000, 6, 0, 1),
   (-1750000, 6, 0, 0),
   (7500000, 5, 4, 0),
   (54000000, 5, 0, 2),
   (1404792990, 5, 0, 1),
   (-1361613691, 5, 0, 0),
   (-3750000, 4, 4, 0),
   (225000000, 4, 1, 0),
   (-81000000, 4, 0, 2),
   (-4268378970, 4, 0, 1),
   (10094442332, 4, 0, 0),
   (-450000000, 3, 1, 0),
   (54000000, 3, 0, 2),
   (4286378970, 3, 0, 1),
   (-16247043591, 3, 0, 0),
   (225000000, 2, 1, 0),
   (-13500000, 2, 0, 2),
   (-1431792990, 2, 0, 1),
   (7665964950, 2, 0, 0),
   (-150000000, 1, 0, 0),
   (-217968750, 0, 0, 0)]

def fuZZ (d h k : ℝ) :=
  boxEval fuZZData (boxPowers d) (boxPowers h) (boxPowers k) / 70312500000

theorem fuZZLeaf1_1 :
    boxCheck fuZZData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuZZPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuZZ d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuZZ
  refine div_pos ?_ (by norm_num : (0:ℝ) < 70312500000)
  refine box_sound ?_ ?_ ?_ fuZZLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuXYData : List BoxTerm :=
  [(-7500000, 5, 7, 0),
   (-9000000, 5, 3, 2),
   (6000000, 5, 3, 1),
   (-1500000, 5, 3, 0),
   (15000000, 4, 3, 2),
   (-80000000, 4, 3, 1),
   (25000000, 4, 3, 0),
   (375000000, 3, 4, 0),
   (-6000000, 3, 3, 2),
   (60000000, 3, 3, 1),
   (-324000000, 3, 3, 0),
   (90000000, 3, 0, 2),
   (-60000000, 3, 0, 1),
   (15000000, 3, 0, 0),
   (-306679299, 2, 3, 0),
   (-135000000, 2, 0, 2),
   (720000000, 2, 0, 1),
   (-225000000, 2, 0, 0),
   (-1253434392, 1, 2, 0),
   (13417929900, 1, 1, 0),
   (45000000, 1, 0, 2),
   (-450000000, 1, 0, 1),
   (-11671136910, 1, 0, 0),
   (69259755, 0, 0, 0)]

def fuXY (d h k : ℝ) :=
  boxEval fuXYData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500000

theorem fuXYLeaf1_1 :
    boxCheck fuXYData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuXYPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuXY d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuXY
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500000)
  refine box_sound ?_ ?_ ?_ fuXYLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuXYHiData : List BoxTerm :=
  [(7500000, 5, 7, 0),
   (9000000, 5, 3, 2),
   (-6000000, 5, 3, 1),
   (1500000, 5, 3, 0),
   (-15000000, 4, 3, 2),
   (80000000, 4, 3, 1),
   (-25000000, 4, 3, 0),
   (-375000000, 3, 4, 0),
   (6000000, 3, 3, 2),
   (-60000000, 3, 3, 1),
   (324000000, 3, 3, 0),
   (-90000000, 3, 0, 2),
   (60000000, 3, 0, 1),
   (-15000000, 3, 0, 0),
   (306679299, 2, 3, 0),
   (135000000, 2, 0, 2),
   (-720000000, 2, 0, 1),
   (225000000, 2, 0, 0),
   (1253434392, 1, 2, 0),
   (-13417929900, 1, 1, 0),
   (-45000000, 1, 0, 2),
   (450000000, 1, 0, 1),
   (11671136910, 1, 0, 0),
   (136052745, 0, 0, 0)]

def fuXYHi (d h k : ℝ) :=
  boxEval fuXYHiData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500000

theorem fuXYHiLeaf1_1 :
    boxCheck fuXYHiData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuXYHiPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuXYHi d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuXYHi
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500000)
  refine box_sound ?_ ?_ ?_ fuXYHiLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuXZData : List BoxTerm :=
  [(-22500000, 5, 4, 1),
   (7500000, 5, 4, 0),
   (-27000000, 5, 0, 3),
   (27000000, 5, 0, 2),
   (-10500000, 5, 0, 1),
   (1500000, 5, 0, 0),
   (37500000, 4, 4, 1),
   (-100000000, 4, 4, 0),
   (90000000, 4, 0, 3),
   (3511982475, 4, 0, 2),
   (-6808068455, 4, 0, 1),
   (3349718145, 4, 0, 0),
   (-15000000, 3, 4, 1),
   (75000000, 3, 4, 0),
   (900000000, 3, 1, 1),
   (-300000000, 3, 1, 0),
   (-108000000, 3, 0, 3),
   (-8536757940, 3, 0, 2),
   (40377769328, 3, 0, 1),
   (-30259048336, 3, 0, 0),
   (-1350000000, 2, 1, 1),
   (3600000000, 2, 1, 0),
   (54000000, 2, 0, 3),
   (6429568455, 2, 0, 2),
   (-48741130773, 2, 0, 1),
   (38340410730, 2, 0, 0),
   (450000000, 1, 1, 1),
   (-2250000000, 1, 1, 0),
   (-9000000, 1, 0, 3),
   (-1431792990, 1, 0, 2),
   (15331929900, 1, 0, 1),
   (-13271136910, 1, 0, 0),
   (-150000000, 0, 0, 1),
   (876562500, 0, 0, 0)]

def fuXZ (d h k : ℝ) :=
  boxEval fuXZData (boxPowers d) (boxPowers h) (boxPowers k) / 70312500000

theorem fuXZLeaf1_1 :
    boxCheck fuXZData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuXZPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuXZ d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuXZ
  refine div_pos ?_ (by norm_num : (0:ℝ) < 70312500000)
  refine box_sound ?_ ?_ ?_ fuXZLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuXZHiData : List BoxTerm :=
  [(22500000, 5, 4, 1),
   (-7500000, 5, 4, 0),
   (27000000, 5, 0, 3),
   (-27000000, 5, 0, 2),
   (10500000, 5, 0, 1),
   (-1500000, 5, 0, 0),
   (-37500000, 4, 4, 1),
   (100000000, 4, 4, 0),
   (-90000000, 4, 0, 3),
   (-3511982475, 4, 0, 2),
   (6808068455, 4, 0, 1),
   (-3349718145, 4, 0, 0),
   (15000000, 3, 4, 1),
   (-75000000, 3, 4, 0),
   (-900000000, 3, 1, 1),
   (300000000, 3, 1, 0),
   (108000000, 3, 0, 3),
   (8536757940, 3, 0, 2),
   (-40377769328, 3, 0, 1),
   (30259048336, 3, 0, 0),
   (1350000000, 2, 1, 1),
   (-3600000000, 2, 1, 0),
   (-54000000, 2, 0, 3),
   (-6429568455, 2, 0, 2),
   (48741130773, 2, 0, 1),
   (-38340410730, 2, 0, 0),
   (-450000000, 1, 1, 1),
   (2250000000, 1, 1, 0),
   (9000000, 1, 0, 3),
   (1431792990, 1, 0, 2),
   (-15331929900, 1, 0, 1),
   (13271136910, 1, 0, 0),
   (150000000, 0, 0, 1),
   (-623437500, 0, 0, 0)]

def fuXZHi (d h k : ℝ) :=
  boxEval fuXZHiData (boxPowers d) (boxPowers h) (boxPowers k) / 70312500000

theorem fuXZHiLeaf1_1 :
    boxCheck fuXZHiData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuXZHiPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuXZHi d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuXZHi
  refine div_pos ?_ (by norm_num : (0:ℝ) < 70312500000)
  refine box_sound ?_ ?_ ?_ fuXZHiLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuYZData : List BoxTerm :=
  [(-48, 6, 3, 1),
   (16, 6, 3, 0),
   (96, 5, 3, 1),
   (-256, 5, 3, 0),
   (-48, 4, 3, 1),
   (240, 4, 3, 0),
   (720, 4, 0, 1),
   (-240, 4, 0, 0),
   (-1440, 3, 0, 1),
   (3840, 3, 0, 0),
   (720, 2, 0, 1),
   (-3600, 2, 0, 0),
   (495, 0, 0, 0)]

def fuYZ (d h k : ℝ) :=
  boxEval fuYZData (boxPowers d) (boxPowers h) (boxPowers k) / 225000

theorem fuYZLeaf1_1 :
    boxCheck fuYZData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuYZPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuYZ d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuYZ
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000)
  refine box_sound ?_ ?_ ?_ fuYZLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def fuYZHiData : List BoxTerm :=
  [(48, 6, 3, 1),
   (-16, 6, 3, 0),
   (-96, 5, 3, 1),
   (256, 5, 3, 0),
   (48, 4, 3, 1),
   (-240, 4, 3, 0),
   (-720, 4, 0, 1),
   (240, 4, 0, 0),
   (1440, 3, 0, 1),
   (-3840, 3, 0, 0),
   (-720, 2, 0, 1),
   (3600, 2, 0, 0),
   (495, 0, 0, 0)]

def fuYZHi (d h k : ℝ) :=
  boxEval fuYZHiData (boxPowers d) (boxPowers h) (boxPowers k) / 225000

theorem fuYZHiLeaf1_1 :
    boxCheck fuYZHiData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem fuYZHiPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < fuYZHi d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fuYZHi
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000)
  refine box_sound ?_ ?_ ?_ fuYZHiLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

#print axioms fuXXData
#print axioms fuXX
#print axioms fuXXLeaf1_1
#print axioms fuXXPos1
#print axioms fuYYData
#print axioms fuYY
#print axioms fuYYLeaf1_1
#print axioms fuYYPos1
#print axioms fuZZData
#print axioms fuZZ
#print axioms fuZZLeaf1_1
#print axioms fuZZPos1
#print axioms fuXYData
#print axioms fuXY
#print axioms fuXYLeaf1_1
#print axioms fuXYPos1
#print axioms fuXYHiData
#print axioms fuXYHi
#print axioms fuXYHiLeaf1_1
#print axioms fuXYHiPos1
#print axioms fuXZData
#print axioms fuXZ
#print axioms fuXZLeaf1_1
#print axioms fuXZPos1
#print axioms fuXZHiData
#print axioms fuXZHi
#print axioms fuXZHiLeaf1_1
#print axioms fuXZHiPos1
#print axioms fuYZData
#print axioms fuYZ
#print axioms fuYZLeaf1_1
#print axioms fuYZPos1
#print axioms fuYZHiData
#print axioms fuYZHi
#print axioms fuYZHiLeaf1_1
#print axioms fuYZHiPos1

end
end MaisO51
