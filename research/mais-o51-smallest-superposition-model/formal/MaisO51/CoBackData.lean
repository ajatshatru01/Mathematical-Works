import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def coBackAData : List BoxTerm :=
  [(-40500000000000000000000, 6, 8, 0),
   (-1260000000000000000000000, 5, 4, 0),
   (2430000000000000000000000, 4, 5, 0),
   (-1944000000000000000000000, 4, 4, 0),
   (3780000000000000000000000, 4, 0, 0),
   (-3366000000000000000000000, 3, 4, 0),
   (37800000000000000000000000, 3, 1, 0),
   (-30240000000000000000000000, 3, 0, 0),
   (-10476000000000000000000000, 2, 3, 0),
   (94500000000000000000000000, 2, 2, 0),
   (-151200000000000000000000000, 2, 1, 0),
   (68913371292813738894910559, 2, 0, 0),
   (-3780000000000000000000000, 1, 1, 0),
   (3024000000000000000000000, 1, 0, 0),
   (1260000000000000000000000, 0, 0, 0)]

def coBackA (d h k : ℝ) :=
  boxEval coBackAData (boxPowers d) (boxPowers h) (boxPowers k) / 227812500000000000000000000

theorem coBackALeaf1_1 :
    natBoxCheck coBackAData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coBackAPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < coBackA d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold coBackA
  refine div_pos ?_ (by norm_num : (0:ℝ) < 227812500000000000000000000)
  refine box_sound ?_ ?_ ?_ (natBox_valid coBackALeaf1_1)
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def coBackMData : List BoxTerm :=
  [(-40500000000000000000000, 6, 8, 0),
   (-540000000000000000000000, 6, 4, 2),
   (360000000000000000000000, 6, 4, 1),
   (-90000000000000000000000, 6, 4, 0),
   (-1800000000000000000000000, 6, 0, 4),
   (2400000000000000000000000, 6, 0, 3),
   (-1400000000000000000000000, 6, 0, 2),
   (400000000000000000000000, 6, 0, 1),
   (-50000000000000000000000, 6, 0, 0),
   (1080000000000000000000000, 5, 4, 2),
   (-3060000000000000000000000, 5, 4, 1),
   (900000000000000000000000, 5, 4, 0),
   (7200000000000000000000000, 5, 0, 4),
   (200000000000000000000000, 5, 0, 3),
   (-40160000000000000000000000, 5, 0, 2),
   (48480000000000000000000000, 5, 0, 1),
   (-16780000000000000000000000, 5, 0, 0),
   (2430000000000000000000000, 4, 5, 0),
   (-540000000000000000000000, 4, 4, 2),
   (2700000000000000000000000, 4, 4, 1),
   (-4104000000000000000000000, 4, 4, 0),
   (16200000000000000000000000, 4, 1, 2),
   (-10800000000000000000000000, 4, 1, 1),
   (2700000000000000000000000, 4, 1, 0),
   (-10800000000000000000000000, 4, 0, 4),
   (-15000000000000000000000000, 4, 0, 3),
   (202660000000000000000000000, 4, 0, 2),
   (-305440000000000000000000000, 4, 0, 1),
   (130140000000000000000000000, 4, 0, 0),
   (-3906000000000000000000000, 3, 4, 0),
   (-32400000000000000000000000, 3, 1, 2),
   (91800000000000000000000000, 3, 1, 1),
   (-27000000000000000000000000, 3, 1, 0),
   (7200000000000000000000000, 3, 0, 4),
   (19800000000000000000000000, 3, 0, 3),
   (-290040000000000000000000000, 3, 0, 2),
   (431760000000000000000000000, 3, 0, 1),
   (-200040000000000000000000000, 3, 0, 0),
   (-13716000000000000000000000, 2, 3, 0),
   (135000000000000000000000000, 2, 2, 0),
   (16200000000000000000000000, 2, 1, 2),
   (-81000000000000000000000000, 2, 1, 1),
   (-151200000000000000000000000, 2, 1, 0),
   (-1800000000000000000000000, 2, 0, 4),
   (-7400000000000000000000000, 2, 0, 3),
   (139740000000000000000000000, 2, 0, 2),
   (-229200000000000000000000000, 2, 0, 1),
   (189715444888529328243851969, 2, 0, 0),
   (-19980000000000000000000000, 1, 1, 0),
   (-10800000000000000000000000, 1, 0, 2),
   (54000000000000000000000000, 1, 0, 1),
   (-27216000000000000000000000, 1, 0, 0),
   (6660000000000000000000000, 0, 0, 0)]

def coBackM (d h k : ℝ) :=
  boxEval coBackMData (boxPowers d) (boxPowers h) (boxPowers k) / 227812500000000000000000000

theorem coBackMLeaf1_1 :
    natBoxCheck coBackMData (boxMatrix 0 1 2) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coBackMLeaf1_2 :
    natBoxCheck coBackMData (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coBackMLeaf1_3 :
    natBoxCheck coBackMData (boxMatrix 1 2 2) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coBackMPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < coBackM d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold coBackM
  refine div_pos ?_ (by norm_num : (0:ℝ) < 227812500000000000000000000)
  rcases le_total d (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ (natBox_valid coBackMLeaf1_1)
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ (natBox_valid coBackMLeaf1_2)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ (natBox_valid coBackMLeaf1_3)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def coBackKData : List BoxTerm :=
  [(-40500000000000000000000, 6, 8, 0),
   (-90000000000000000000000, 6, 4, 4),
   (-50000000000000000000000, 6, 0, 8),
   (2700000000000000000000000, 5, 4, 1),
   (-1800000000000000000000000, 5, 4, 0),
   (3000000000000000000000000, 5, 0, 5),
   (-4540000000000000000000000, 5, 0, 4),
   (-15240000000000000000000000, 5, 0, 3),
   (2430000000000000000000000, 4, 5, 0),
   (-4104000000000000000000000, 4, 4, 0),
   (2700000000000000000000000, 4, 1, 4),
   (-4560000000000000000000000, 4, 0, 4),
   (145500000000000000000000000, 4, 0, 2),
   (-16200000000000000000000000, 4, 0, 1),
   (5400000000000000000000000, 4, 0, 0),
   (-3906000000000000000000000, 3, 4, 0),
   (-81000000000000000000000000, 3, 1, 1),
   (54000000000000000000000000, 3, 1, 0),
   (-1800000000000000000000000, 3, 0, 4),
   (-168000000000000000000000000, 3, 0, 1),
   (-30240000000000000000000000, 3, 0, 0),
   (-13716000000000000000000000, 2, 3, 0),
   (135000000000000000000000000, 2, 2, 0),
   (-151200000000000000000000000, 2, 1, 0),
   (54000000000000000000000000, 2, 0, 1),
   (135715444888529328243851969, 2, 0, 0),
   (-19980000000000000000000000, 1, 1, 0),
   (-27216000000000000000000000, 1, 0, 0),
   (6660000000000000000000000, 0, 0, 0)]

def coBackK (d h k : ℝ) :=
  boxEval coBackKData (boxPowers d) (boxPowers h) (boxPowers k) / 227812500000000000000000000

theorem coBackKLeaf1_1 :
    natBoxCheck coBackKData (boxMatrix 0 1 2) (boxMatrix 0 1 1) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coBackKLeaf1_2 :
    natBoxCheck coBackKData (boxMatrix 1 2 2) (boxMatrix 0 1 1) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coBackKLeaf1_3 :
    natBoxCheck coBackKData (boxMatrix 0 1 1) (boxMatrix 0 1 2) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem coBackKLeaf1_4 :
    natBoxCheck coBackKData (boxMatrix 0 1 1) (boxMatrix 2 3 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem coBackKLeaf1_5 :
    natBoxCheck coBackKData (boxMatrix 0 1 1) (boxMatrix 2 3 4) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem coBackKLeaf1_6 :
    natBoxCheck coBackKData (boxMatrix 0 1 2) (boxMatrix 6 7 8) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem coBackKLeaf1_7 :
    natBoxCheck coBackKData (boxMatrix 1 2 2) (boxMatrix 6 7 8) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem coBackKLeaf1_8 :
    natBoxCheck coBackKData (boxMatrix 0 1 2) (boxMatrix 6 7 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem coBackKLeaf1_9 :
    natBoxCheck coBackKData (boxMatrix 1 2 2) (boxMatrix 6 7 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem coBackKLeaf1_10 :
    natBoxCheck coBackKData (boxMatrix 0 1 2) (boxMatrix 7 8 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem coBackKLeaf1_11 :
    natBoxCheck coBackKData (boxMatrix 1 2 2) (boxMatrix 7 8 8) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem coBackKLeaf1_12 :
    natBoxCheck coBackKData (boxMatrix 1 2 2) (boxMatrix 7 8 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem coBackKPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < coBackK d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold coBackK
  refine div_pos ?_ (by norm_num : (0:ℝ) < 227812500000000000000000000)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_1)
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_2)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_3)
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · rcases le_total k (3/4 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_4)
          · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_5)
          · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
      · rcases le_total h (7/8 : ℝ) with s3|s3
        · rcases le_total k (3/4 : ℝ) with s4|s4
          · rcases le_total d (1/2 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_6)
              · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_7)
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · rcases le_total d (1/2 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_8)
              · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_9)
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · rcases le_total d (1/2 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_10)
            · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
            · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
          · rcases le_total k (3/4 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_11)
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ (natBox_valid coBackKLeaf1_12)
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

#print axioms coBackAData
#print axioms coBackA
#print axioms coBackALeaf1_1
#print axioms coBackAPos1
#print axioms coBackMData
#print axioms coBackM
#print axioms coBackMLeaf1_1
#print axioms coBackMLeaf1_2
#print axioms coBackMLeaf1_3
#print axioms coBackMPos1
#print axioms coBackKData
#print axioms coBackK
#print axioms coBackKLeaf1_1
#print axioms coBackKLeaf1_2
#print axioms coBackKLeaf1_3
#print axioms coBackKLeaf1_4
#print axioms coBackKLeaf1_5
#print axioms coBackKLeaf1_6
#print axioms coBackKLeaf1_7
#print axioms coBackKLeaf1_8
#print axioms coBackKLeaf1_9
#print axioms coBackKLeaf1_10
#print axioms coBackKLeaf1_11
#print axioms coBackKLeaf1_12
#print axioms coBackKPos1

end
end MaisO51
