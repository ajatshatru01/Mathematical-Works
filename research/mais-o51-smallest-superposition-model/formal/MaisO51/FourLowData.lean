import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def flXXData : List BoxTerm :=
  [(-1875, 4, 8, 0),
   (-4500, 4, 4, 2),
   (3000, 4, 4, 1),
   (-750, 4, 4, 0),
   (-2700, 4, 0, 4),
   (3600, 4, 0, 3),
   (-2100, 4, 0, 2),
   (600, 4, 0, 1),
   (-75, 4, 0, 0),
   (6000, 3, 4, 2),
   (-32000, 3, 4, 1),
   (10000, 3, 4, 0),
   (7200, 3, 0, 4),
   (375000, 3, 0, 3),
   (-1090340, 3, 0, 2),
   (1072920, 3, 0, 1),
   (-353470, 3, 0, 0),
   (90000, 2, 5, 0),
   (-1800, 2, 4, 2),
   (18000, 2, 4, 1),
   (-97200, 2, 4, 0),
   (108000, 2, 1, 2),
   (-72000, 2, 1, 1),
   (18000, 2, 1, 0),
   (-6480, 2, 0, 4),
   (-683640, 2, 0, 3),
   (4850088, 2, 0, 2),
   (-7269072, 2, 0, 1),
   (3230520, 2, 0, 0),
   (-61365, 1, 4, 0),
   (-108000, 1, 1, 2),
   (576000, 1, 1, 1),
   (-180000, 1, 1, 0),
   (2160, 1, 0, 4),
   (343260, 1, 0, 3),
   (-3903102, 1, 0, 2),
   (6140760, 1, 0, 1),
   (-2860278, 1, 0, 0),
   (-167280, 0, 3, 0),
   (2686500, 0, 2, 0),
   (18000, 0, 1, 2),
   (-180000, 0, 1, 1),
   (-4673700, 0, 1, 0),
   (-180, 0, 0, 4),
   (-38220, 0, 0, 3),
   (613860, 0, 0, 2),
   (-1062740, 0, 0, 1),
   (2768251, 0, 0, 0)]

def flXX (d h k : ℝ) :=
  boxEval flXXData (boxPowers d) (boxPowers h) (boxPowers k) / 5625000

theorem flXXLeaf1_1 :
    boxCheck flXXData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flXXPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flXX d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flXX
  refine div_pos ?_ (by norm_num : (0:ℝ) < 5625000)
  refine box_sound ?_ ?_ ?_ flXXLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flYYData : List BoxTerm :=
  [(-350, 6, 6, 0),
   (-180, 6, 2, 2),
   (120, 6, 2, 1),
   (-30, 6, 2, 0),
   (360, 5, 2, 2),
   (-1920, 5, 2, 1),
   (600, 5, 2, 0),
   (15000, 4, 3, 0),
   (-180, 4, 2, 2),
   (1800, 4, 2, 1),
   (-9720, 4, 2, 0),
   (-12273, 3, 2, 0),
   (-50184, 2, 1, 0),
   (268650, 2, 0, 0),
   (-84375, 0, 0, 0)]

def flYY (d h k : ℝ) :=
  boxEval flYYData (boxPowers d) (boxPowers h) (boxPowers k) / 562500

theorem flYYLeaf1_1 :
    boxCheck flYYData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flYYPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flYY d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flYY
  refine div_pos ?_ (by norm_num : (0:ℝ) < 562500)
  refine box_sound ?_ ?_ ?_ flYYLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flZZData : List BoxTerm :=
  [(-600, 6, 4, 0),
   (-2160, 6, 0, 2),
   (1440, 6, 0, 1),
   (-280, 6, 0, 0),
   (1200, 5, 4, 0),
   (8640, 5, 0, 2),
   (225000, 5, 0, 1),
   (-218068, 5, 0, 0),
   (-600, 4, 4, 0),
   (36000, 4, 1, 0),
   (-12960, 4, 0, 2),
   (-683640, 4, 0, 1),
   (1616696, 4, 0, 0),
   (-72000, 3, 1, 0),
   (8640, 3, 0, 2),
   (686520, 3, 0, 1),
   (-2602068, 3, 0, 0),
   (36000, 2, 1, 0),
   (-2160, 2, 0, 2),
   (-229320, 2, 0, 1),
   (1227720, 2, 0, 0),
   (-24000, 1, 0, 0),
   (-34875, 0, 0, 0)]

def flZZ (d h k : ℝ) :=
  boxEval flZZData (boxPowers d) (boxPowers h) (boxPowers k) / 11250000

theorem flZZLeaf1_1 :
    boxCheck flZZData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flZZPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flZZ d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flZZ
  refine div_pos ?_ (by norm_num : (0:ℝ) < 11250000)
  refine box_sound ?_ ?_ ?_ flZZLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flXYData : List BoxTerm :=
  [(-1200, 5, 7, 0),
   (-1440, 5, 3, 2),
   (960, 5, 3, 1),
   (-240, 5, 3, 0),
   (2400, 4, 3, 2),
   (-12800, 4, 3, 1),
   (4000, 4, 3, 0),
   (60000, 3, 4, 0),
   (-960, 3, 3, 2),
   (9600, 3, 3, 1),
   (-51840, 3, 3, 0),
   (14400, 3, 0, 2),
   (-9600, 3, 0, 1),
   (2400, 3, 0, 0),
   (-49092, 2, 3, 0),
   (-21600, 2, 0, 2),
   (115200, 2, 0, 1),
   (-36000, 2, 0, 0),
   (-200736, 1, 2, 0),
   (2149200, 1, 1, 0),
   (7200, 1, 0, 2),
   (-72000, 1, 0, 1),
   (-1869480, 1, 0, 0),
   (10965, 0, 0, 0)]

def flXY (d h k : ℝ) :=
  boxEval flXYData (boxPowers d) (boxPowers h) (boxPowers k) / 2250000

theorem flXYLeaf1_1 :
    boxCheck flXYData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flXYPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flXY d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flXY
  refine div_pos ?_ (by norm_num : (0:ℝ) < 2250000)
  refine box_sound ?_ ?_ ?_ flXYLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flXYHiData : List BoxTerm :=
  [(1200, 5, 7, 0),
   (1440, 5, 3, 2),
   (-960, 5, 3, 1),
   (240, 5, 3, 0),
   (-2400, 4, 3, 2),
   (12800, 4, 3, 1),
   (-4000, 4, 3, 0),
   (-60000, 3, 4, 0),
   (960, 3, 3, 2),
   (-9600, 3, 3, 1),
   (51840, 3, 3, 0),
   (-14400, 3, 0, 2),
   (9600, 3, 0, 1),
   (-2400, 3, 0, 0),
   (49092, 2, 3, 0),
   (21600, 2, 0, 2),
   (-115200, 2, 0, 1),
   (36000, 2, 0, 0),
   (200736, 1, 2, 0),
   (-2149200, 1, 1, 0),
   (-7200, 1, 0, 2),
   (72000, 1, 0, 1),
   (1869480, 1, 0, 0),
   (21885, 0, 0, 0)]

def flXYHi (d h k : ℝ) :=
  boxEval flXYHiData (boxPowers d) (boxPowers h) (boxPowers k) / 2250000

theorem flXYHiLeaf1_1 :
    boxCheck flXYHiData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flXYHiPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flXYHi d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flXYHi
  refine div_pos ?_ (by norm_num : (0:ℝ) < 2250000)
  refine box_sound ?_ ?_ ?_ flXYHiLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flXZData : List BoxTerm :=
  [(-1800, 5, 4, 1),
   (600, 5, 4, 0),
   (-2160, 5, 0, 3),
   (2160, 5, 0, 2),
   (-840, 5, 0, 1),
   (120, 5, 0, 0),
   (3000, 4, 4, 1),
   (-8000, 4, 4, 0),
   (7200, 4, 0, 3),
   (281250, 4, 0, 2),
   (-545170, 4, 0, 1),
   (268230, 4, 0, 0),
   (-1200, 3, 4, 1),
   (6000, 3, 4, 0),
   (72000, 3, 1, 1),
   (-24000, 3, 1, 0),
   (-8640, 3, 0, 3),
   (-683640, 3, 0, 2),
   (3233392, 3, 0, 1),
   (-2423024, 3, 0, 0),
   (-108000, 2, 1, 1),
   (288000, 2, 1, 0),
   (4320, 2, 0, 3),
   (514890, 2, 0, 2),
   (-3903102, 2, 0, 1),
   (3070380, 2, 0, 0),
   (36000, 1, 1, 1),
   (-180000, 1, 1, 0),
   (-720, 1, 0, 3),
   (-114660, 1, 0, 2),
   (1227720, 1, 0, 1),
   (-1062740, 1, 0, 0),
   (-12000, 0, 0, 1),
   (70125, 0, 0, 0)]

def flXZ (d h k : ℝ) :=
  boxEval flXZData (boxPowers d) (boxPowers h) (boxPowers k) / 5625000

theorem flXZLeaf1_1 :
    boxCheck flXZData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flXZPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flXZ d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flXZ
  refine div_pos ?_ (by norm_num : (0:ℝ) < 5625000)
  refine box_sound ?_ ?_ ?_ flXZLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flXZHiData : List BoxTerm :=
  [(1800, 5, 4, 1),
   (-600, 5, 4, 0),
   (2160, 5, 0, 3),
   (-2160, 5, 0, 2),
   (840, 5, 0, 1),
   (-120, 5, 0, 0),
   (-3000, 4, 4, 1),
   (8000, 4, 4, 0),
   (-7200, 4, 0, 3),
   (-281250, 4, 0, 2),
   (545170, 4, 0, 1),
   (-268230, 4, 0, 0),
   (1200, 3, 4, 1),
   (-6000, 3, 4, 0),
   (-72000, 3, 1, 1),
   (24000, 3, 1, 0),
   (8640, 3, 0, 3),
   (683640, 3, 0, 2),
   (-3233392, 3, 0, 1),
   (2423024, 3, 0, 0),
   (108000, 2, 1, 1),
   (-288000, 2, 1, 0),
   (-4320, 2, 0, 3),
   (-514890, 2, 0, 2),
   (3903102, 2, 0, 1),
   (-3070380, 2, 0, 0),
   (-36000, 1, 1, 1),
   (180000, 1, 1, 0),
   (720, 1, 0, 3),
   (114660, 1, 0, 2),
   (-1227720, 1, 0, 1),
   (1062740, 1, 0, 0),
   (12000, 0, 0, 1),
   (-49875, 0, 0, 0)]

def flXZHi (d h k : ℝ) :=
  boxEval flXZHiData (boxPowers d) (boxPowers h) (boxPowers k) / 5625000

theorem flXZHiLeaf1_1 :
    boxCheck flXZHiData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flXZHiPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flXZHi d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flXZHi
  refine div_pos ?_ (by norm_num : (0:ℝ) < 5625000)
  refine box_sound ?_ ?_ ?_ flXZHiLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flYZData : List BoxTerm :=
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

def flYZ (d h k : ℝ) :=
  boxEval flYZData (boxPowers d) (boxPowers h) (boxPowers k) / 225000

theorem flYZLeaf1_1 :
    boxCheck flYZData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flYZPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flYZ d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flYZ
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000)
  refine box_sound ?_ ?_ ?_ flYZLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

def flYZHiData : List BoxTerm :=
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

def flYZHi (d h k : ℝ) :=
  boxEval flYZHiData (boxPowers d) (boxPowers h) (boxPowers k) / 225000

theorem flYZHiLeaf1_1 :
    boxCheck flYZHiData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 65 81 100) = true := by
  decide +kernel

theorem flYZHiPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (13/20 : ℝ) (81/100)) :
    0 < flYZHi d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold flYZHi
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000)
  refine box_sound ?_ ?_ ?_ flYZHiLeaf1_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 65 81 100 <;> norm_num <;> linarith

#print axioms flXXData
#print axioms flXX
#print axioms flXXLeaf1_1
#print axioms flXXPos1
#print axioms flYYData
#print axioms flYY
#print axioms flYYLeaf1_1
#print axioms flYYPos1
#print axioms flZZData
#print axioms flZZ
#print axioms flZZLeaf1_1
#print axioms flZZPos1
#print axioms flXYData
#print axioms flXY
#print axioms flXYLeaf1_1
#print axioms flXYPos1
#print axioms flXYHiData
#print axioms flXYHi
#print axioms flXYHiLeaf1_1
#print axioms flXYHiPos1
#print axioms flXZData
#print axioms flXZ
#print axioms flXZLeaf1_1
#print axioms flXZPos1
#print axioms flXZHiData
#print axioms flXZHi
#print axioms flXZHiLeaf1_1
#print axioms flXZHiPos1
#print axioms flYZData
#print axioms flYZ
#print axioms flYZLeaf1_1
#print axioms flYZPos1
#print axioms flYZHiData
#print axioms flYZHi
#print axioms flYZHiLeaf1_1
#print axioms flYZHiPos1

end
end MaisO51
