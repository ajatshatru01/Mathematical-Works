import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def coFrontAData : List BoxTerm :=
  [(-500000000000000000000, 4, 8, 0),
   (-12600000000000000000000, 3, 4, 0),
   (30000000000000000000000, 2, 5, 0),
   (-24000000000000000000000, 2, 4, 0),
   (46620000000000000000000, 2, 0, 0),
   (-40000000000000000000000, 1, 4, 0),
   (378000000000000000000000, 1, 1, 0),
   (-302400000000000000000000, 1, 0, 0),
   (-120000000000000000000000, 0, 3, 0),
   (1050000000000000000000000, 0, 2, 0),
   (-1680000000000000000000000, 0, 1, 0),
   (766735786523852978298047, 0, 0, 0)]

def coFrontA (d h k : ℝ) :=
  boxEval coFrontAData (boxPowers d) (boxPowers h) (boxPowers k) / 2812500000000000000000000

theorem coFrontALeaf1_1 :
    natBoxCheck coFrontAData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontAPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < coFrontA d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold coFrontA
  refine div_pos ?_ (by norm_num : (0:ℝ) < 2812500000000000000000000)
  refine box_sound ?_ ?_ ?_ (natBox_valid coFrontALeaf1_1)
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def coFrontMData : List BoxTerm :=
  [(-50000000000000000000000, 6, 8, 0),
   (-540000000000000000000000, 6, 4, 2),
   (360000000000000000000000, 6, 4, 1),
   (-90000000000000000000000, 6, 4, 0),
   (-1458000000000000000000000, 6, 0, 4),
   (1944000000000000000000000, 6, 0, 3),
   (-1134000000000000000000000, 6, 0, 2),
   (324000000000000000000000, 6, 0, 1),
   (-40500000000000000000000, 6, 0, 0),
   (1080000000000000000000000, 5, 4, 2),
   (-3060000000000000000000000, 5, 4, 1),
   (900000000000000000000000, 5, 4, 0),
   (5832000000000000000000000, 5, 0, 4),
   (2448000000000000000000000, 5, 0, 3),
   (-38016000000000000000000000, 5, 0, 2),
   (44298000000000000000000000, 5, 0, 1),
   (-15192000000000000000000000, 5, 0, 0),
   (3000000000000000000000000, 4, 5, 0),
   (-540000000000000000000000, 4, 4, 2),
   (2700000000000000000000000, 4, 4, 1),
   (-4560000000000000000000000, 4, 4, 0),
   (16200000000000000000000000, 4, 1, 2),
   (-10800000000000000000000000, 4, 1, 1),
   (2700000000000000000000000, 4, 1, 0),
   (-8748000000000000000000000, 4, 0, 4),
   (-19008000000000000000000000, 4, 0, 3),
   (189810000000000000000000000, 4, 0, 2),
   (-278226000000000000000000000, 4, 0, 1),
   (117576000000000000000000000, 4, 0, 0),
   (-4540000000000000000000000, 3, 4, 0),
   (-32400000000000000000000000, 3, 1, 2),
   (91800000000000000000000000, 3, 1, 1),
   (-27000000000000000000000000, 3, 1, 0),
   (5832000000000000000000000, 3, 0, 4),
   (22896000000000000000000000, 3, 0, 3),
   (-271836000000000000000000000, 3, 0, 2),
   (392004000000000000000000000, 3, 0, 1),
   (-180216000000000000000000000, 3, 0, 0),
   (-15240000000000000000000000, 2, 3, 0),
   (145500000000000000000000000, 2, 2, 0),
   (16200000000000000000000000, 2, 1, 2),
   (-81000000000000000000000000, 2, 1, 1),
   (-168000000000000000000000000, 2, 1, 0),
   (-1458000000000000000000000, 2, 0, 4),
   (-8280000000000000000000000, 2, 0, 3),
   (131976000000000000000000000, 2, 0, 2),
   (-212400000000000000000000000, 2, 0, 1),
   (189715444888529328243851969, 2, 0, 0),
   (-16200000000000000000000000, 1, 1, 0),
   (-10800000000000000000000000, 1, 0, 2),
   (54000000000000000000000000, 1, 0, 1),
   (-30240000000000000000000000, 1, 0, 0),
   (5400000000000000000000000, 0, 0, 0)]

def coFrontM (d h k : ℝ) :=
  boxEval coFrontMData (boxPowers d) (boxPowers h) (boxPowers k) / 281250000000000000000000000

theorem coFrontMLeaf1_1 :
    natBoxCheck coFrontMData (boxMatrix 0 1 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_2 :
    natBoxCheck coFrontMData (boxMatrix 0 1 2) (boxMatrix 2 3 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_3 :
    natBoxCheck coFrontMData (boxMatrix 0 1 2) (boxMatrix 3 4 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_4 :
    natBoxCheck coFrontMData (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_5 :
    natBoxCheck coFrontMData (boxMatrix 1 2 2) (boxMatrix 2 3 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_6 :
    natBoxCheck coFrontMData (boxMatrix 4 5 8) (boxMatrix 6 7 8) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_7 :
    natBoxCheck coFrontMData (boxMatrix 5 6 8) (boxMatrix 12 13 16) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_8 :
    natBoxCheck coFrontMData (boxMatrix 10 11 16) (boxMatrix 13 14 16) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_9 :
    natBoxCheck coFrontMData (boxMatrix 11 12 16) (boxMatrix 13 14 16) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_10 :
    natBoxCheck coFrontMData (boxMatrix 2 3 4) (boxMatrix 6 7 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_11 :
    natBoxCheck coFrontMData (boxMatrix 4 5 8) (boxMatrix 7 8 8) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_12 :
    natBoxCheck coFrontMData (boxMatrix 5 6 8) (boxMatrix 7 8 8) (boxMatrix 0 1 4) = true := by
  decide +kernel

theorem coFrontMLeaf1_13 :
    natBoxCheck coFrontMData (boxMatrix 5 6 8) (boxMatrix 7 8 8) (boxMatrix 1 2 4) = true := by
  decide +kernel

theorem coFrontMLeaf1_14 :
    natBoxCheck coFrontMData (boxMatrix 2 3 4) (boxMatrix 7 8 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem coFrontMLeaf1_15 :
    natBoxCheck coFrontMData (boxMatrix 3 4 4) (boxMatrix 12 13 16) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_16 :
    natBoxCheck coFrontMData (boxMatrix 3 4 4) (boxMatrix 13 14 16) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMLeaf1_17 :
    natBoxCheck coFrontMData (boxMatrix 3 4 4) (boxMatrix 7 8 8) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem coFrontMPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < coFrontM d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold coFrontM
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000000000000000000)
  rcases le_total d (1/2 : ℝ) with s0|s0
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_1)
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_2)
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_3)
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_4)
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_5)
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · rcases le_total d (3/4 : ℝ) with s3|s3
        · rcases le_total h (7/8 : ℝ) with s4|s4
          · rcases le_total k (1/2 : ℝ) with s5|s5
            · rcases le_total d (5/8 : ℝ) with s6|s6
              · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_6)
                · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
                · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
                · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
              · rcases le_total h (13/16 : ℝ) with s7|s7
                · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_7)
                  · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                  · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
                · rcases le_total d (11/16 : ℝ) with s8|s8
                  · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_8)
                    · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith
                    · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
                  · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_9)
                    · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith
                    · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_10)
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
              · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
          · rcases le_total k (1/2 : ℝ) with s5|s5
            · rcases le_total d (5/8 : ℝ) with s6|s6
              · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_11)
                · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
                · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
              · rcases le_total k (1/4 : ℝ) with s7|s7
                · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_12)
                  · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith
                · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_13)
                  · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_14)
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
              · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
              · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · rcases le_total h (7/8 : ℝ) with s4|s4
          · rcases le_total h (13/16 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_15)
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
              · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
              · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_16)
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
              · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
              · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
          · refine box_sound ?_ ?_ ?_ (natBox_valid coFrontMLeaf1_17)
            · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
            · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
            · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms coFrontAData
#print axioms coFrontA
#print axioms coFrontALeaf1_1
#print axioms coFrontAPos1
#print axioms coFrontMData
#print axioms coFrontM
#print axioms coFrontMLeaf1_1
#print axioms coFrontMLeaf1_2
#print axioms coFrontMLeaf1_3
#print axioms coFrontMLeaf1_4
#print axioms coFrontMLeaf1_5
#print axioms coFrontMLeaf1_6
#print axioms coFrontMLeaf1_7
#print axioms coFrontMLeaf1_8
#print axioms coFrontMLeaf1_9
#print axioms coFrontMLeaf1_10
#print axioms coFrontMLeaf1_11
#print axioms coFrontMLeaf1_12
#print axioms coFrontMLeaf1_13
#print axioms coFrontMLeaf1_14
#print axioms coFrontMLeaf1_15
#print axioms coFrontMLeaf1_16
#print axioms coFrontMLeaf1_17
#print axioms coFrontMPos1

end
end MaisO51
