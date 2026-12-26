import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def fifthMixedData : List BoxTerm :=
  [(-640000000, 6, 8, 0),
   (-7680000000, 6, 4, 2),
   (5120000000, 6, 4, 1),
   (-1280000000, 6, 4, 0),
   (-23040000000, 6, 0, 4),
   (30720000000, 6, 0, 3),
   (-17920000000, 6, 0, 2),
   (5120000000, 6, 0, 1),
   (-640000000, 6, 0, 0),
   (15360000000, 5, 4, 2),
   (-24320000000, 5, 4, 1),
   (6400000000, 5, 4, 0),
   (92160000000, 5, 0, 4),
   (-104942228080, 5, 0, 3),
   (-33311989456, 5, 0, 2),
   (93464880688, 5, 0, 1),
   (-34567108768, 5, 0, 0),
   (19200000000, 4, 5, 0),
   (-7680000000, 4, 4, 2),
   (19200000000, 4, 4, 1),
   (-23040000000, 4, 4, 0),
   (115200000000, 4, 1, 2),
   (-76800000000, 4, 1, 1),
   (19200000000, 4, 1, 0),
   (-138240000000, 4, 0, 4),
   (130506684240, 4, 0, 3),
   (222210623612, 4, 0, 2),
   (-371304854328, 4, 0, 1),
   (140191100860, 4, 0, 0),
   (-33283554384, 3, 4, 0),
   (-230400000000, 3, 1, 2),
   (364800000000, 3, 1, 1),
   (-96000000000, 3, 1, 0),
   (92160000000, 3, 0, 4),
   (-69066684240, 3, 0, 3),
   (-349605278856, 3, 0, 2),
   (439199947280, 3, 0, 1),
   (-174127984184, 3, 0, 0),
   (-20483554384, 2, 3, 0),
   (240066644700, 2, 2, 0),
   (115200000000, 2, 1, 2),
   (-288000000000, 2, 1, 1),
   (-115279973640, 2, 1, 0),
   (-23040000000, 2, 0, 4),
   (12782228080, 2, 0, 3),
   (255426644700, 2, 0, 2),
   (-358479973640, 2, 0, 1),
   (218942868167, 2, 0, 0),
   (-115253315760, 1, 1, 0),
   (-76800000000, 1, 0, 2),
   (192000000000, 1, 0, 1),
   (-46048010544, 1, 0, 0),
   (38417771920, 0, 0, 0)]

def fifthMixed (d h k : ℝ) :=
  boxEval fifthMixedData (boxPowers d) (boxPowers h) (boxPowers k) / 225000000000

theorem fifthMixedLeaf1_1 :
    boxCheck fifthMixedData (boxMatrix 0 1 1) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthMixedPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthMixed d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthMixed
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000000000)
  refine box_sound ?_ ?_ ?_ fifthMixedLeaf1_1
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

def fifthSmallData : List BoxTerm :=
  [(-640000000, 6, 8, 0),
   (-1280000000, 6, 4, 4),
   (-640000000, 6, 0, 8),
   (19200000000, 5, 4, 1),
   (-12800000000, 5, 4, 0),
   (19200000000, 5, 0, 5),
   (-33283554384, 5, 0, 4),
   (-20483554384, 5, 0, 3),
   (19200000000, 4, 5, 0),
   (-23040000000, 4, 4, 0),
   (19200000000, 4, 1, 4),
   (-23040000000, 4, 0, 4),
   (240066644700, 4, 0, 2),
   (-115253315760, 4, 0, 1),
   (38417771920, 4, 0, 0),
   (-33283554384, 3, 4, 0),
   (-288000000000, 3, 1, 1),
   (192000000000, 3, 1, 0),
   (-12800000000, 3, 0, 4),
   (-115279973640, 3, 0, 1),
   (-46048010544, 3, 0, 0),
   (-20483554384, 2, 3, 0),
   (240066644700, 2, 2, 0),
   (-115279973640, 2, 1, 0),
   (192000000000, 2, 0, 1),
   (26942868167, 2, 0, 0),
   (-115253315760, 1, 1, 0),
   (-46048010544, 1, 0, 0),
   (38417771920, 0, 0, 0)]

def fifthSmall (d h k : ℝ) :=
  boxEval fifthSmallData (boxPowers d) (boxPowers h) (boxPowers k) / 225000000000

theorem fifthSmallLeaf1_1 :
    boxCheck fifthSmallData (boxMatrix 0 1 2) (boxMatrix 0 1 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthSmallLeaf1_2 :
    boxCheck fifthSmallData (boxMatrix 1 2 2) (boxMatrix 0 1 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fifthSmallLeaf1_3 :
    boxCheck fifthSmallData (boxMatrix 2 3 4) (boxMatrix 1 2 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fifthSmallLeaf1_4 :
    boxCheck fifthSmallData (boxMatrix 3 4 4) (boxMatrix 1 2 4) (boxMatrix 0 1 2) = true := by
  decide +kernel

theorem fifthSmallLeaf1_5 :
    boxCheck fifthSmallData (boxMatrix 1 2 2) (boxMatrix 0 1 2) (boxMatrix 1 2 2) = true := by
  decide +kernel

theorem fifthSmallLeaf1_6 :
    boxCheck fifthSmallData (boxMatrix 0 1 2) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthSmallLeaf1_7 :
    boxCheck fifthSmallData (boxMatrix 2 3 4) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthSmallLeaf1_8 :
    boxCheck fifthSmallData (boxMatrix 3 4 4) (boxMatrix 1 2 2) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem fifthSmallPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < fifthSmall d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold fifthSmall
  refine div_pos ?_ (by norm_num : (0:ℝ) < 225000000000)
  rcases le_total h (1/2 : ℝ) with s0|s0
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_1
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total k (1/2 : ℝ) with s2|s2
      · rcases le_total h (1/4 : ℝ) with s3|s3
        · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_2
          · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
          · apply box_matrix_test 0 1 4 <;> norm_num <;> linarith
          · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
        · rcases le_total d (3/4 : ℝ) with s4|s4
          · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_3
            · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
            · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith
            · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
          · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_4
            · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
            · apply box_matrix_test 1 2 4 <;> norm_num <;> linarith
            · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_5
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
  · rcases le_total d (1/2 : ℝ) with s1|s1
    · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_6
      · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
      · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
      · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
    · rcases le_total d (3/4 : ℝ) with s2|s2
      · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_7
        · apply box_matrix_test 2 3 4 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
      · refine box_sound ?_ ?_ ?_ fifthSmallLeaf1_8
        · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
        · apply box_matrix_test 1 2 2 <;> norm_num <;> linarith
        · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

#print axioms fifthMixedData
#print axioms fifthMixed
#print axioms fifthMixedLeaf1_1
#print axioms fifthMixedPos1
#print axioms fifthSmallData
#print axioms fifthSmall
#print axioms fifthSmallLeaf1_1
#print axioms fifthSmallLeaf1_2
#print axioms fifthSmallLeaf1_3
#print axioms fifthSmallLeaf1_4
#print axioms fifthSmallLeaf1_5
#print axioms fifthSmallLeaf1_6
#print axioms fifthSmallLeaf1_7
#print axioms fifthSmallLeaf1_8
#print axioms fifthSmallPos1

end
end MaisO51
