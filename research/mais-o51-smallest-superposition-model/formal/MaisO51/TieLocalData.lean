import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def tieLocalRatioData : List BoxTerm :=
  [(-25, 6, 8, 0),
   (-50, 5, 8, 0),
   (-1000, 5, 4, 0),
   (-75, 4, 8, 0),
   (1500, 4, 5, 0),
   (1500, 4, 4, 1),
   (-4400, 4, 4, 0),
   (3000, 4, 0, 0),
   (-100, 3, 8, 0),
   (3000, 3, 5, 0),
   (3000, 3, 4, 1),
   (-10100, 3, 4, 0),
   (30000, 3, 1, 0),
   (-9000, 3, 0, 1),
   (-10800, 3, 0, 0),
   (22, 2, 7, 0),
   (22, 2, 6, 1),
   (22, 2, 5, 2),
   (22, 2, 4, 3),
   (-660, 2, 4, 0),
   (22, 2, 3, 4),
   (-1320, 2, 3, 1),
   (2222, 2, 3, 0),
   (22, 2, 2, 5),
   (-1320, 2, 2, 2),
   (2222, 2, 2, 1),
   (22, 2, 1, 6),
   (1500, 2, 1, 4),
   (-1320, 2, 1, 3),
   (2222, 2, 1, 2),
   (-75, 2, 0, 8),
   (22, 2, 0, 7),
   (1500, 2, 0, 5),
   (-5060, 2, 0, 4),
   (2222, 2, 0, 3),
   (-5580, 2, 0, 0),
   (-50, 1, 0, 8),
   (-1000, 1, 0, 4),
   (-25, 0, 0, 8)]

def tieLocalRatio (d h k : ℝ) :=
  boxEval tieLocalRatioData (boxPowers d) (boxPowers h) (boxPowers k) / 140625

theorem tieLocalRatioLeaf1_1 :
    boxCheck tieLocalRatioData (boxMatrix 19 20 20) (boxMatrix 77 82 100) (boxMatrix 77 82 100) = true := by
  decide +kernel

theorem tieLocalRatioPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (77/100 : ℝ) (41/50))
    (h2 : k ∈ Icc (77/100 : ℝ) (41/50)) :
    0 < tieLocalRatio d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieLocalRatio
  refine div_pos ?_ (by norm_num : (0:ℝ) < 140625)
  refine box_sound ?_ ?_ ?_ tieLocalRatioLeaf1_1
  · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith

def tieLocalBiasData : List BoxTerm :=
  [(3200, 0, 7, 0),
   (3200, 0, 6, 1),
   (-693, 0, 6, 0),
   (3200, 0, 5, 2),
   (-1298, 0, 5, 1),
   (3200, 0, 4, 3),
   (-1595, 0, 4, 2),
   (-96000, 0, 4, 0),
   (3200, 0, 3, 4),
   (-1276, 0, 3, 3),
   (-192000, 0, 3, 1),
   (360160, 0, 3, 0),
   (3200, 0, 2, 5),
   (-1595, 0, 2, 4),
   (-192000, 0, 2, 2),
   (412960, 0, 2, 1),
   (-140448, 0, 2, 0),
   (3200, 0, 1, 6),
   (-1298, 0, 1, 5),
   (-192000, 0, 1, 3),
   (412960, 0, 1, 2),
   (-200640, 0, 1, 1),
   (-164736, 0, 1, 0),
   (3200, 0, 0, 7),
   (-693, 0, 0, 6),
   (-96000, 0, 0, 4),
   (360160, 0, 0, 3),
   (-140448, 0, 0, 2),
   (-164736, 0, 0, 1),
   (124800, 0, 0, 0)]

def tieLocalBias (d h k : ℝ) :=
  boxEval tieLocalBiasData (boxPowers d) (boxPowers h) (boxPowers k) / 3960000

theorem tieLocalBiasLeaf1_1 :
    boxCheck tieLocalBiasData (boxMatrix 19 20 20) (boxMatrix 77 82 100) (boxMatrix 77 82 100) = true := by
  decide +kernel

theorem tieLocalBiasPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (77/100 : ℝ) (41/50))
    (h2 : k ∈ Icc (77/100 : ℝ) (41/50)) :
    0 < tieLocalBias d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieLocalBias
  refine div_pos ?_ (by norm_num : (0:ℝ) < 3960000)
  refine box_sound ?_ ?_ ?_ tieLocalBiasLeaf1_1
  · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith

def tieLocalCrossData : List BoxTerm :=
  [(-4, 0, 7, 0),
   (-4, 0, 6, 1),
   (-4, 0, 5, 2),
   (-4, 0, 4, 3),
   (120, 0, 4, 0),
   (-4, 0, 3, 4),
   (240, 0, 3, 1),
   (-404, 0, 3, 0),
   (-4, 0, 2, 5),
   (240, 0, 2, 2),
   (-404, 0, 2, 1),
   (-4, 0, 1, 6),
   (240, 0, 1, 3),
   (-404, 0, 1, 2),
   (-4, 0, 0, 7),
   (120, 0, 0, 4),
   (-404, 0, 0, 3),
   (1560, 0, 0, 0)]

def tieLocalCross (d h k : ℝ) :=
  boxEval tieLocalCrossData (boxPowers d) (boxPowers h) (boxPowers k) / 5625

theorem tieLocalCrossLeaf1_1 :
    boxCheck tieLocalCrossData (boxMatrix 19 20 20) (boxMatrix 77 82 100) (boxMatrix 77 82 100) = true := by
  decide +kernel

theorem tieLocalCrossPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (19/20 : ℝ) (1/1))
    (h1 : h ∈ Icc (77/100 : ℝ) (41/50))
    (h2 : k ∈ Icc (77/100 : ℝ) (41/50)) :
    0 < tieLocalCross d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold tieLocalCross
  refine div_pos ?_ (by norm_num : (0:ℝ) < 5625)
  refine box_sound ?_ ?_ ?_ tieLocalCrossLeaf1_1
  · apply box_matrix_test 19 20 20 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith
  · apply box_matrix_test 77 82 100 <;> norm_num <;> linarith

#print axioms tieLocalRatioData
#print axioms tieLocalRatio
#print axioms tieLocalRatioLeaf1_1
#print axioms tieLocalRatioPos1
#print axioms tieLocalBiasData
#print axioms tieLocalBias
#print axioms tieLocalBiasLeaf1_1
#print axioms tieLocalBiasPos1
#print axioms tieLocalCrossData
#print axioms tieLocalCross
#print axioms tieLocalCrossLeaf1_1
#print axioms tieLocalCrossPos1

end
end MaisO51
