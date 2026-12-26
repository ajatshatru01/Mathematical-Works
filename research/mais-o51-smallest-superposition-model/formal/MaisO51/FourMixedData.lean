import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fwMixData : List BoxTerm :=
  [(-3125000, 6, 8, 0),
   (-7500000, 6, 4, 2),
   (5000000, 6, 4, 1),
   (-1250000, 6, 4, 0),
   (-4500000, 6, 0, 4),
   (6000000, 6, 0, 3),
   (-3500000, 6, 0, 2),
   (1000000, 6, 0, 1),
   (-125000, 6, 0, 0),
   (15000000, 5, 4, 2),
   (-80000000, 5, 4, 1),
   (25000000, 5, 4, 0),
   (18000000, 5, 0, 4),
   (936528660, 5, 0, 3),
   (-2723227382, 5, 0, 2),
   (2679774516, 5, 0, 1),
   (-882849361, 5, 0, 0),
   (375000000, 4, 5, 0),
   (-7500000, 4, 4, 2),
   (75000000, 4, 4, 1),
   (-405000000, 4, 4, 0),
   (450000000, 4, 1, 2),
   (-300000000, 4, 1, 1),
   (75000000, 4, 1, 0),
   (-27000000, 4, 0, 4),
   (-2845585980, 4, 0, 3),
   (20188884664, 4, 0, 2),
   (-30259048336, 4, 0, 1),
   (13447872580, 4, 0, 0),
   (-511132165, 3, 4, 0),
   (-900000000, 3, 1, 2),
   (4800000000, 3, 1, 1),
   (-1500000000, 3, 1, 0),
   (18000000, 3, 0, 4),
   (2857585980, 3, 0, 3),
   (-32494087182, 3, 0, 2),
   (51120547640, 3, 0, 1),
   (-23812046438, 3, 0, 0),
   (-4178114640, 2, 3, 0),
   (67089649500, 2, 2, 0),
   (450000000, 2, 1, 2),
   (-4500000000, 2, 1, 1),
   (-116711369100, 2, 1, 0),
   (-4500000, 2, 0, 4),
   (-954528660, 2, 0, 3),
   (15331929900, 2, 0, 2),
   (-26542273820, 2, 0, 1),
   (69664594078, 2, 0, 0),
   (-667929900, 1, 1, 0),
   (-300000000, 1, 0, 2),
   (3000000000, 1, 0, 1),
   (-2098863090, 1, 0, 0),
   (222643300, 0, 0, 0)]

def fwMix (d h k : ℝ) :=
  boxEval fwMixData (boxPowers d) (boxPowers h) (boxPowers k) / 281250000000

theorem fwMixLeaf1_1 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwMixLeaf1_2 :
    boxCheck fwMixData (boxMatrix 0 13 40) (boxMatrix 1 2 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fwMixLeaf1_3 :
    boxCheck fwMixData (boxMatrix 13 26 40) (boxMatrix 1 2 2) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fwMixLeaf1_4 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 2 3 4) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem fwMixLeaf1_5 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 6 7 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem fwMixLeaf1_6 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 14 15 16) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem fwMixLeaf1_7 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 30 31 32) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem fwMixLeaf1_8 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 31 32 32) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem fwMixLeaf1_9 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 14 15 16) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem fwMixLeaf1_10 :
    boxCheck fwMixData (boxMatrix 0 13 20) (boxMatrix 15 16 16) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem fwMixPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (13/20))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fwMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ fwMixLeaf1_1
    · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total k (1/2 : ℝ) with s1|s1
    · rcases le_total d (13/40 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ fwMixLeaf1_2
        · apply box_matrix_test 0 13 40 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ fwMixLeaf1_3
        · apply box_matrix_test 13 26 40 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · rcases le_total h (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ fwMixLeaf1_4
        · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · rcases le_total h (7/8 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ fwMixLeaf1_5
          · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
          · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · rcases le_total k (3/4 : ℝ) with s4|s4
          · rcases le_total h (15/16 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ fwMixLeaf1_6
              · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
              · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith
              · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · rcases le_total h (31/32 : ℝ) with s6|s6
              · refine box_sound ?_ ?_ ?_ fwMixLeaf1_7
                · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
                · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
              · refine box_sound ?_ ?_ ?_ fwMixLeaf1_8
                · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
                · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
          · rcases le_total h (15/16 : ℝ) with s5|s5
            · refine box_sound ?_ ?_ ?_ fwMixLeaf1_9
              · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
              · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ fwMixLeaf1_10
              · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith
              · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

theorem fwMixLeaf2_1 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwMixLeaf2_2 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 2 3 4) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fwMixLeaf2_3 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 3 4 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fwMixLeaf2_4 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 6 7 8) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem fwMixLeaf2_5 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 14 15 16) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem fwMixLeaf2_6 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 30 31 32) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem fwMixLeaf2_7 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 31 32 32) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem fwMixLeaf2_8 :
    boxCheck fwMixData (boxMatrix 37 50 50) (boxMatrix 15 16 16) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem fwMixPos2 {d h k : ℝ}
    (h0 : d ∈ Icc (37/50 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fwMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ fwMixLeaf2_1
    · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · rcases le_total h (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ fwMixLeaf2_2
      · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ fwMixLeaf2_3
        · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · rcases le_total h (7/8 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ fwMixLeaf2_4
          · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
          · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · rcases le_total h (15/16 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ?_ fwMixLeaf2_5
            · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
            · apply box_matrix_test 14 15 16 <;> norm_num <;> linarith
            · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
          · rcases le_total k (3/4 : ℝ) with s5|s5
            · rcases le_total h (31/32 : ℝ) with s6|s6
              · refine box_sound ?_ ?_ ?_ fwMixLeaf2_6
                · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
                · apply box_matrix_test 30 31 32 <;> norm_num <;> linarith
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
              · refine box_sound ?_ ?_ ?_ fwMixLeaf2_7
                · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
                · apply box_matrix_test 31 32 32 <;> norm_num <;> linarith
                · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · refine box_sound ?_ ?_ ?_ fwMixLeaf2_8
              · apply box_matrix_test 37 50 50 <;> norm_num <;> linarith
              · apply box_matrix_test 15 16 16 <;> norm_num <;> linarith
              · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

theorem fwMixLeaf3_1 :
    boxCheck fwMixData (boxMatrix 65 74 100) (boxMatrix 0 49 50) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fwMixLeaf3_2 :
    boxCheck fwMixData (boxMatrix 65 74 100) (boxMatrix 0 49 50) (boxMatrix 2 3 4) = true := by
  decide +kernel

theorem fwMixLeaf3_3 :
    boxCheck fwMixData (boxMatrix 65 74 100) (boxMatrix 0 49 50) (boxMatrix 3 4 4) = true := by
  decide +kernel

theorem fwMixPos3 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (0/1 : ℝ) (49/50))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fwMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  rcases le_total k (1/2 : ℝ) with s0|s0
  · refine box_sound ?_ ?_ ?_ fwMixLeaf3_1
    · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
    · apply box_matrix_test 0 49 50 <;> norm_num <;> linarith
    · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · rcases le_total k (3/4 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ fwMixLeaf3_2
      · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
      · apply box_matrix_test 0 49 50 <;> norm_num <;> linarith
      · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
    · refine box_sound ?_ ?_ ?_ fwMixLeaf3_3
      · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
      · apply box_matrix_test 0 49 50 <;> norm_num <;> linarith
      · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith

theorem fwMixLeaf4_1 :
    boxCheck fwMixData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 0 13 20) = true := by
  decide +kernel

theorem fwMixPos4 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (13/20)) :
    0 < fwMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  refine box_sound ?_ ?_ ?_ fwMixLeaf4_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 0 13 20 <;> norm_num <;> linarith

theorem fwMixLeaf5_1 :
    boxCheck fwMixData (boxMatrix 65 74 100) (boxMatrix 49 50 50) (boxMatrix 81 100 100) = true := by
  decide +kernel

theorem fwMixPos5 {d h k : ℝ}
    (h0 : d ∈ Icc (13/20 : ℝ) (37/50))
    (h1 : h ∈ Icc (49/50 : ℝ) (1/1))
    (h2 : k ∈ Icc (81/100 : ℝ) (1/1)) :
    0 < fwMix d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fwMix
  refine div_pos ?_ (by norm_num : (0:ℝ) < 281250000000)
  refine box_sound ?_ ?_ ?_ fwMixLeaf5_1
  · apply box_matrix_test 65 74 100 <;> norm_num <;> linarith
  · apply box_matrix_test 49 50 50 <;> norm_num <;> linarith
  · apply box_matrix_test 81 100 100 <;> norm_num <;> linarith

#print axioms fwMixData
#print axioms fwMix
#print axioms fwMixLeaf1_1
#print axioms fwMixLeaf1_2
#print axioms fwMixLeaf1_3
#print axioms fwMixLeaf1_4
#print axioms fwMixLeaf1_5
#print axioms fwMixLeaf1_6
#print axioms fwMixLeaf1_7
#print axioms fwMixLeaf1_8
#print axioms fwMixLeaf1_9
#print axioms fwMixLeaf1_10
#print axioms fwMixPos1
#print axioms fwMixLeaf2_1
#print axioms fwMixLeaf2_2
#print axioms fwMixLeaf2_3
#print axioms fwMixLeaf2_4
#print axioms fwMixLeaf2_5
#print axioms fwMixLeaf2_6
#print axioms fwMixLeaf2_7
#print axioms fwMixLeaf2_8
#print axioms fwMixPos2
#print axioms fwMixLeaf3_1
#print axioms fwMixLeaf3_2
#print axioms fwMixLeaf3_3
#print axioms fwMixPos3
#print axioms fwMixLeaf4_1
#print axioms fwMixPos4
#print axioms fwMixLeaf5_1
#print axioms fwMixPos5

end
end MaisO51
