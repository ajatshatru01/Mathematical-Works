import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def tieSmallData : List BoxTerm :=
  [(-2500, 6, 8, 0),
   (-5000, 6, 4, 4),
   (-2500, 6, 0, 8),
   (150000, 5, 4, 1),
   (-100000, 5, 4, 0),
   (150000, 5, 0, 5),
   (-230000, 5, 0, 4),
   (-780000, 5, 0, 3),
   (150000, 4, 5, 0),
   (-240000, 4, 4, 0),
   (150000, 4, 1, 4),
   (-240000, 4, 0, 4),
   (7500000, 4, 0, 2),
   (-900000, 4, 0, 1),
   (300000, 4, 0, 0),
   (-230000, 3, 4, 0),
   (-4500000, 3, 1, 1),
   (3000000, 3, 1, 0),
   (-100000, 3, 0, 4),
   (-8400000, 3, 0, 1),
   (-1680000, 3, 0, 0),
   (-780000, 2, 3, 0),
   (7500000, 2, 2, 0),
   (-8400000, 2, 1, 0),
   (3000000, 2, 0, 1),
   (7191027, 2, 0, 0),
   (-900000, 1, 1, 0),
   (-1680000, 1, 0, 0),
   (300000, 0, 0, 0)]

def tieSmall (d h k : ℝ) :=
  boxEval tieSmallData (boxPowers d) (boxPowers h) (boxPowers k) / 14062500

theorem tieSmallLeaf1_1 :
    boxCheck tieSmallData (boxMatrix 0 19 40) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieSmallLeaf1_2 :
    boxCheck tieSmallData (boxMatrix 19 38 40) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieSmallLeaf1_3 :
    boxCheck tieSmallData (boxMatrix 0 19 80) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieSmallLeaf1_4 :
    boxCheck tieSmallData (boxMatrix 19 38 80) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem tieSmallLeaf1_5 :
    boxCheck tieSmallData (boxMatrix 19 38 40) (boxMatrix 1 2 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem tieSmallLeaf1_6 :
    boxCheck tieSmallData (boxMatrix 19 38 40) (boxMatrix 2 3 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem tieSmallLeaf1_7 :
    boxCheck tieSmallData (boxMatrix 19 38 40) (boxMatrix 2 3 4) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem tieSmallLeaf1_8 :
    boxCheck tieSmallData (boxMatrix 19 38 40) (boxMatrix 3 4 4) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem tieSmallLeaf1_9 :
    boxCheck tieSmallData (boxMatrix 38 57 80) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem tieSmallLeaf1_10 :
    boxCheck tieSmallData (boxMatrix 57 76 80) (boxMatrix 12 13 16) (boxMatrix 12 13 16) = true := by
  decide +kernel

theorem tieSmallLeaf1_11 :
    boxCheck tieSmallData (boxMatrix 114 133 160) (boxMatrix 12 13 16) (boxMatrix 13 14 16) = true := by
  decide +kernel

theorem tieSmallLeaf1_12 :
    boxCheck tieSmallData (boxMatrix 133 152 160) (boxMatrix 24 25 32) (boxMatrix 26 27 32) = true := by
  decide +kernel

theorem tieSmallLeaf1_13 :
    boxCheck tieSmallData (boxMatrix 266 285 320) (boxMatrix 25 26 32) (boxMatrix 26 27 32) = true := by
  decide +kernel

theorem tieSmallLeaf1_14 :
    boxCheck tieSmallData (boxMatrix 285 304 320) (boxMatrix 25 26 32) (boxMatrix 26 27 32) = true := by
  decide +kernel

theorem tieSmallLeaf1_15 :
    boxCheck tieSmallData (boxMatrix 133 152 160) (boxMatrix 12 13 16) (boxMatrix 27 28 32) = true := by
  decide +kernel

theorem tieSmallLeaf1_16 :
    boxCheck tieSmallData (boxMatrix 57 76 80) (boxMatrix 13 14 16) (boxMatrix 12 13 16) = true := by
  decide +kernel

theorem tieSmallLeaf1_17 :
    boxCheck tieSmallData (boxMatrix 114 133 160) (boxMatrix 13 14 16) (boxMatrix 13 14 16) = true := by
  decide +kernel

theorem tieSmallLeaf1_18 :
    boxCheck tieSmallData (boxMatrix 133 152 160) (boxMatrix 13 14 16) (boxMatrix 26 27 32) = true := by
  decide +kernel

theorem tieSmallLeaf1_19 :
    boxCheck tieSmallData (boxMatrix 133 152 160) (boxMatrix 13 14 16) (boxMatrix 27 28 32) = true := by
  decide +kernel

theorem tieSmallLeaf1_20 :
    boxCheck tieSmallData (boxMatrix 38 57 80) (boxMatrix 6 7 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem tieSmallLeaf1_21 :
    boxCheck tieSmallData (boxMatrix 114 133 160) (boxMatrix 6 7 8) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem tieSmallLeaf1_22 :
    boxCheck tieSmallData (boxMatrix 133 152 160) (boxMatrix 12 13 16) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem tieSmallLeaf1_23 :
    boxCheck tieSmallData (boxMatrix 133 152 160) (boxMatrix 13 14 16) (boxMatrix 7 8 8) = true := by
  decide +kernel

theorem tieSmallLeaf1_24 :
    boxCheck tieSmallData (boxMatrix 38 57 80) (boxMatrix 7 8 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem tieSmallLeaf1_25 :
    boxCheck tieSmallData (boxMatrix 57 76 80) (boxMatrix 7 8 8) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem tieSmallPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (19/20))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < tieSmall d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieSmall
  refine div_pos ?_ (by norm_num : (0:ℝ) < 14062500)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · rcases le_total d (19/40 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_1
      · apply box_matrix_test 0 19 40 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_2
      · apply box_matrix_test 19 38 40 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total d (19/40 : ℝ) with s1|s1
    · rcases le_total d (19/80 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_3
        · apply box_matrix_test 0 19 80 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_4
        · apply box_matrix_test 19 38 80 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_5
        · apply box_matrix_test 19 38 40 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · rcases le_total h (3/4 : ℝ) with s3|s3
        · rcases le_total k (3/4 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_6
            · apply box_matrix_test 19 38 40 <;> norm_num <;> linarith
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_7
            · apply box_matrix_test 19 38 40 <;> norm_num <;> linarith
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · rcases le_total k (3/4 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_8
            · apply box_matrix_test 19 38 40 <;> norm_num <;> linarith
            · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · rcases le_total h (7/8 : ℝ) with s5|s5
            · rcases le_total k (7/8 : ℝ) with s6|s6
              · rcases le_total d (57/80 : ℝ) with s7|s7
                · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_9
                  · apply box_matrix_test 38 57 80 <;> norm_num <;> linarith
                  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
                · rcases le_total h (13/16 : ℝ) with s8|s8
                  · rcases le_total k (13/16 : ℝ) with s9|s9
                    · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_10
                      · apply box_matrix_test 57 76 80 <;> norm_num <;> linarith
                      · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                      · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                    · rcases le_total d (133/160 : ℝ) with s10|s10
                      · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_11
                        · apply box_matrix_test 114 133 160 <;> norm_num <;> linarith
                        · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                        · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                      · rcases le_total k (27/32 : ℝ) with s11|s11
                        · rcases le_total h (25/32 : ℝ) with s12|s12
                          · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_12
                            · apply box_matrix_test 133 152 160 <;> norm_num <;> linarith
                            · apply box_matrix_test 24 25 32 <;> norm_num <;> linarith
                            · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith
                          · rcases le_total d (57/64 : ℝ) with s13|s13
                            · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_13
                              · apply box_matrix_test 266 285 320 <;> norm_num <;> linarith
                              · apply box_matrix_test 25 26 32 <;> norm_num <;> linarith
                              · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith
                            · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_14
                              · apply box_matrix_test 285 304 320 <;> norm_num <;> linarith
                              · apply box_matrix_test 25 26 32 <;> norm_num <;> linarith
                              · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith
                        · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_15
                          · apply box_matrix_test 133 152 160 <;> norm_num <;> linarith
                          · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                          · apply box_matrix_test 27 28 32 <;> norm_num <;> linarith
                  · rcases le_total k (13/16 : ℝ) with s9|s9
                    · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_16
                      · apply box_matrix_test 57 76 80 <;> norm_num <;> linarith
                      · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                      · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                    · rcases le_total d (133/160 : ℝ) with s10|s10
                      · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_17
                        · apply box_matrix_test 114 133 160 <;> norm_num <;> linarith
                        · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                        · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                      · rcases le_total k (27/32 : ℝ) with s11|s11
                        · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_18
                          · apply box_matrix_test 133 152 160 <;> norm_num <;> linarith
                          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                          · apply box_matrix_test 26 27 32 <;> norm_num <;> linarith
                        · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_19
                          · apply box_matrix_test 133 152 160 <;> norm_num <;> linarith
                          · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                          · apply box_matrix_test 27 28 32 <;> norm_num <;> linarith
              · rcases le_total d (57/80 : ℝ) with s7|s7
                · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_20
                  · apply box_matrix_test 38 57 80 <;> norm_num <;> linarith
                  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
                  · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                · rcases le_total d (133/160 : ℝ) with s8|s8
                  · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_21
                    · apply box_matrix_test 114 133 160 <;> norm_num <;> linarith
                    · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
                    · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                  · rcases le_total h (13/16 : ℝ) with s9|s9
                    · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_22
                      · apply box_matrix_test 133 152 160 <;> norm_num <;> linarith
                      · apply box_matrix_test 12 13 16 <;> norm_num <;> linarith
                      · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                    · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_23
                      · apply box_matrix_test 133 152 160 <;> norm_num <;> linarith
                      · apply box_matrix_test 13 14 16 <;> norm_num <;> linarith
                      · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
            · rcases le_total d (57/80 : ℝ) with s6|s6
              · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_24
                · apply box_matrix_test 38 57 80 <;> norm_num <;> linarith
                · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
              · refine box_sound ?_ ?_ ?_ tieSmallLeaf1_25
                · apply box_matrix_test 57 76 80 <;> norm_num <;> linarith
                · apply box_matrix_test 7 8 8 <;> norm_num <;> linarith
                · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

#print axioms tieSmallData
#print axioms tieSmall
#print axioms tieSmallLeaf1_1
#print axioms tieSmallLeaf1_2
#print axioms tieSmallLeaf1_3
#print axioms tieSmallLeaf1_4
#print axioms tieSmallLeaf1_5
#print axioms tieSmallLeaf1_6
#print axioms tieSmallLeaf1_7
#print axioms tieSmallLeaf1_8
#print axioms tieSmallLeaf1_9
#print axioms tieSmallLeaf1_10
#print axioms tieSmallLeaf1_11
#print axioms tieSmallLeaf1_12
#print axioms tieSmallLeaf1_13
#print axioms tieSmallLeaf1_14
#print axioms tieSmallLeaf1_15
#print axioms tieSmallLeaf1_16
#print axioms tieSmallLeaf1_17
#print axioms tieSmallLeaf1_18
#print axioms tieSmallLeaf1_19
#print axioms tieSmallLeaf1_20
#print axioms tieSmallLeaf1_21
#print axioms tieSmallLeaf1_22
#print axioms tieSmallLeaf1_23
#print axioms tieSmallLeaf1_24
#print axioms tieSmallLeaf1_25
#print axioms tieSmallPos1

end
end MaisO51
