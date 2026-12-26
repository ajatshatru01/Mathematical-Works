import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def onesBox : Fin 9 → BoxVector ℤ := fun _ _ => 1

theorem ones_test : BoxTest onesBox 1 := by
  intro f _ h
  have he : boxCast (onesBox 0) = boxPowers 1 := by
    funext i
    simp [boxCast,onesBox,boxPowers]
  rw [← he]
  exact h 0

def thirdAffData : List BoxTerm :=
  [(-2500000000000, 6, 8, 0),
   (-30000000000000, 5, 4, 0),
   (90000000000000, 4, 5, 0),
   (-60000000000000, 4, 4, 0),
   (91311520500000, 4, 0, 0),
   (-120437173500000, 3, 4, 0),
   (540000000000000, 3, 1, 0),
   (-360000000000000, 3, 0, 0),
   (-120874347000000, 2, 3, 0),
   (821803684500000, 2, 2, 0),
   (-1095738246000000, 2, 1, 0),
   (380881125580203, 2, 0, 0),
   (-7869123000000, 1, 1, 0),
   (5246082000000, 1, 0, 0),
   (2623041000000, 0, 0, 0)]

def thirdAff (d h k : ℝ) :=
  boxEval thirdAffData (boxPowers d) (boxPowers h) (boxPowers k) / 1822500000000000

theorem thirdAffLeaf1_1 :
    boxCheck thirdAffData (boxMatrix 0 1 1) (boxMatrix 0 1 2) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_2 :
    boxCheck thirdAffData (boxMatrix 0 1 4) (boxMatrix 2 3 4) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_3 :
    boxCheck thirdAffData (boxMatrix 1 2 4) (boxMatrix 4 5 8) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_4 :
    boxCheck thirdAffData (boxMatrix 2 3 8) (boxMatrix 5 6 8) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_5 :
    boxCheck thirdAffData (boxMatrix 6 7 16) (boxMatrix 10 11 16) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_6 :
    boxCheck thirdAffData (boxMatrix 14 15 32) (boxMatrix 20 21 32) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_7 :
    boxCheck thirdAffData (boxMatrix 15 16 32) (boxMatrix 20 21 32) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_8 :
    boxCheck thirdAffData (boxMatrix 28 29 64) (boxMatrix 42 43 64) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_9 :
    boxCheck thirdAffData (boxMatrix 58 59 128) (boxMatrix 168 169 256) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_10 :
    boxCheck thirdAffData (boxMatrix 58 59 128) (boxMatrix 169 170 256) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_11 :
    boxCheck thirdAffData (boxMatrix 59 60 128) (boxMatrix 84 85 128) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_12 :
    boxCheck thirdAffData (boxMatrix 29 30 64) (boxMatrix 85 86 128) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_13 :
    boxCheck thirdAffData (boxMatrix 14 15 32) (boxMatrix 43 44 64) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_14 :
    boxCheck thirdAffData (boxMatrix 15 16 32) (boxMatrix 21 22 32) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_15 :
    boxCheck thirdAffData (boxMatrix 3 4 8) (boxMatrix 11 12 16) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_16 :
    boxCheck thirdAffData (boxMatrix 0 1 4) (boxMatrix 3 4 4) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_17 :
    boxCheck thirdAffData (boxMatrix 1 2 4) (boxMatrix 3 4 4) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_18 :
    boxCheck thirdAffData (boxMatrix 1 2 2) (boxMatrix 4 5 8) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_19 :
    boxCheck thirdAffData (boxMatrix 1 2 2) (boxMatrix 5 6 8) onesBox = true := by
  decide +kernel

theorem thirdAffLeaf1_20 :
    boxCheck thirdAffData (boxMatrix 1 2 2) (boxMatrix 3 4 4) onesBox = true := by
  decide +kernel

theorem thirdAffPos1 {d h : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    :
    0 < thirdAff d h 1 := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  unfold thirdAff
  refine div_pos ?_ (by norm_num : (0:ℝ) < 1822500000000000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_1
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · rcases le_total d (1/4 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_2
          · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith
          · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · rcases le_total h (5/8 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_3
            · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith
            · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
          · rcases le_total d (3/8 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_4
              · apply box_matrix_test 2 3 8 <;> norm_num <;> linarith
              · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
            · rcases le_total h (11/16 : ℝ) with s6|s6
              · rcases le_total d (7/16 : ℝ) with s7|s7
                · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_5
                  · apply box_matrix_test 6 7 16 <;> norm_num <;> linarith
                  · apply box_matrix_test 10 11 16 <;> norm_num <;> linarith
                · rcases le_total h (21/32 : ℝ) with s8|s8
                  · rcases le_total d (15/32 : ℝ) with s9|s9
                    · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_6
                      · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith
                      · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith
                    · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_7
                      · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith
                      · apply box_matrix_test 20 21 32 <;> norm_num <;> linarith
                  · rcases le_total d (15/32 : ℝ) with s9|s9
                    · rcases le_total h (43/64 : ℝ) with s10|s10
                      · rcases le_total d (29/64 : ℝ) with s11|s11
                        · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_8
                          · apply box_matrix_test 28 29 64 <;> norm_num <;> linarith
                          · apply box_matrix_test 42 43 64 <;> norm_num <;> linarith
                        · rcases le_total h (85/128 : ℝ) with s12|s12
                          · rcases le_total d (59/128 : ℝ) with s13|s13
                            · rcases le_total h (169/256 : ℝ) with s14|s14
                              · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_9
                                · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith
                                · apply box_matrix_test 168 169 256 <;> norm_num <;> linarith
                              · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_10
                                · apply box_matrix_test 58 59 128 <;> norm_num <;> linarith
                                · apply box_matrix_test 169 170 256 <;> norm_num <;> linarith
                            · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_11
                              · apply box_matrix_test 59 60 128 <;> norm_num <;> linarith
                              · apply box_matrix_test 84 85 128 <;> norm_num <;> linarith
                          · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_12
                            · apply box_matrix_test 29 30 64 <;> norm_num <;> linarith
                            · apply box_matrix_test 85 86 128 <;> norm_num <;> linarith
                      · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_13
                        · apply box_matrix_test 14 15 32 <;> norm_num <;> linarith
                        · apply box_matrix_test 43 44 64 <;> norm_num <;> linarith
                    · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_14
                      · apply box_matrix_test 15 16 32 <;> norm_num <;> linarith
                      · apply box_matrix_test 21 22 32 <;> norm_num <;> linarith
              · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_15
                · apply box_matrix_test 3 4 8 <;> norm_num <;> linarith
                · apply box_matrix_test 11 12 16 <;> norm_num <;> linarith
      · rcases le_total d (1/4 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_16
          · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_17
          · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith
          · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · rcases le_total h (5/8 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_18
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
          · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
        · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_19
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
          · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ones_test thirdAffLeaf1_20
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

def thirdMixData : List BoxTerm :=
  [(-2500000000000, 6, 8, 0),
   (-30000000000000, 6, 4, 2),
   (20000000000000, 6, 4, 1),
   (-5000000000000, 6, 4, 0),
   (-90000000000000, 6, 0, 4),
   (120000000000000, 6, 0, 3),
   (-70000000000000, 6, 0, 2),
   (20000000000000, 6, 0, 1),
   (-2500000000000, 6, 0, 0),
   (60000000000000, 5, 4, 2),
   (-110000000000000, 5, 4, 1),
   (30000000000000, 5, 4, 0),
   (360000000000000, 5, 0, 4),
   (-357376959000000, 5, 0, 3),
   (-405246082000000, 5, 0, 2),
   (674371735000000, 5, 0, 1),
   (-241311520500000, 5, 0, 0),
   (90000000000000, 4, 5, 0),
   (-30000000000000, 4, 4, 2),
   (90000000000000, 4, 4, 1),
   (-120000000000000, 4, 4, 0),
   (540000000000000, 4, 1, 2),
   (-360000000000000, 4, 1, 1),
   (90000000000000, 4, 1, 0),
   (-540000000000000, 4, 0, 4),
   (352130877000000, 4, 0, 3),
   (1932295848500000, 4, 0, 2),
   (-2930109981000000, 4, 0, 1),
   (1146557602500000, 4, 0, 0),
   (-150437173500000, 3, 4, 0),
   (-1080000000000000, 3, 1, 2),
   (1980000000000000, 3, 1, 1),
   (-540000000000000, 3, 1, 0),
   (360000000000000, 3, 0, 4),
   (-112130877000000, 3, 0, 3),
   (-2728853451000000, 3, 0, 2),
   (3571476492000000, 3, 0, 1),
   (-1510492164000000, 3, 0, 0),
   (-180874347000000, 2, 3, 0),
   (1631803684500000, 2, 2, 0),
   (540000000000000, 2, 1, 2),
   (-1620000000000000, 2, 1, 1),
   (-1095738246000000, 2, 1, 0),
   (-90000000000000, 2, 0, 4),
   (-2623041000000, 2, 0, 3),
   (1631803684500000, 2, 0, 2),
   (-2415738246000000, 2, 0, 1),
   (1652586147580203, 2, 0, 0),
   (-547869123000000, 1, 1, 0),
   (-360000000000000, 1, 0, 2),
   (1080000000000000, 1, 0, 1),
   (-354753918000000, 1, 0, 0),
   (182623041000000, 0, 0, 0)]

def thirdMix (d h k : ℝ) :=
  boxEval thirdMixData (boxPowers d) (boxPowers h) (boxPowers k) / 1822500000000000

theorem thirdMixLeaf1_1 :
    boxCheck thirdMixData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem thirdMixPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < thirdMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold thirdMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 1822500000000000)
  refine box_sound ?_ ?_ ?_ thirdMixLeaf1_1
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms onesBox
#print axioms ones_test
#print axioms thirdAffData
#print axioms thirdAff
#print axioms thirdAffLeaf1_1
#print axioms thirdAffLeaf1_2
#print axioms thirdAffLeaf1_3
#print axioms thirdAffLeaf1_4
#print axioms thirdAffLeaf1_5
#print axioms thirdAffLeaf1_6
#print axioms thirdAffLeaf1_7
#print axioms thirdAffLeaf1_8
#print axioms thirdAffLeaf1_9
#print axioms thirdAffLeaf1_10
#print axioms thirdAffLeaf1_11
#print axioms thirdAffLeaf1_12
#print axioms thirdAffLeaf1_13
#print axioms thirdAffLeaf1_14
#print axioms thirdAffLeaf1_15
#print axioms thirdAffLeaf1_16
#print axioms thirdAffLeaf1_17
#print axioms thirdAffLeaf1_18
#print axioms thirdAffLeaf1_19
#print axioms thirdAffLeaf1_20
#print axioms thirdAffPos1
#print axioms thirdMixData
#print axioms thirdMix
#print axioms thirdMixLeaf1_1
#print axioms thirdMixPos1

end
end MaisO51
