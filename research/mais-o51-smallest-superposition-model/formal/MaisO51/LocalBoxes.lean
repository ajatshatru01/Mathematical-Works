import MaisO51.HalfBoxTrial

namespace MaisO51
noncomputable section
open Set

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def lowerRatioData : List BoxTerm :=
  [(-500, 6, 8, 0),
   (-1000, 5, 8, 0),
   (-16000, 5, 4, 0),
   (-1500, 4, 8, 0),
   (24000, 4, 5, 0),
   (24000, 4, 4, 1),
   (-68000, 4, 4, 0),
   (58112, 4, 0, 0),
   (-2000, 3, 8, 0),
   (48000, 3, 5, 0),
   (48000, 3, 4, 1),
   (-159264, 3, 4, 0),
   (384000, 3, 1, 0),
   (-174336, 3, 0, 1),
   (-41024, 3, 0, 0),
   (625, 2, 7, 0),
   (625, 2, 6, 1),
   (625, 2, 5, 2),
   (625, 2, 4, 3),
   (-15000, 2, 4, 0),
   (625, 2, 3, 4),
   (-30000, 2, 3, 1),
   (49770, 2, 3, 0),
   (625, 2, 2, 5),
   (-30000, 2, 2, 2),
   (49770, 2, 2, 1),
   (625, 2, 1, 6),
   (24000, 2, 1, 4),
   (-30000, 2, 1, 3),
   (49770, 2, 1, 2),
   (-1500, 2, 0, 8),
   (625, 2, 0, 7),
   (24000, 2, 0, 5),
   (-83000, 2, 0, 4),
   (49770, 2, 0, 3),
   (-116368, 2, 0, 0),
   (-1000, 1, 0, 8),
   (-16000, 1, 0, 4),
   (-500, 0, 0, 8)]

def lowerRatio (d h k : ℝ) :=
  boxEval lowerRatioData (boxPowers d) (boxPowers h) (boxPowers k) / 1152000

theorem lowerRatioLeaf1_1 :
    boxCheck lowerRatioData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem lowerRatioPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (3/4 : ℝ) (7/8)) :
    0 < lowerRatio d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold lowerRatio
  refine div_pos ?_ (by norm_num : (0:ℝ) < 1152000)
  refine box_sound ?_ ?_ ?_ lowerRatioLeaf1_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith

def lowerBiasData : List BoxTerm :=
  [(128000, 0, 7, 0),
   (128000, 0, 6, 1),
   (-39375, 0, 6, 0),
   (128000, 0, 5, 2),
   (-73750, 0, 5, 1),
   (128000, 0, 4, 3),
   (-90625, 0, 4, 2),
   (-3072000, 0, 4, 0),
   (128000, 0, 3, 4),
   (-72500, 0, 3, 3),
   (-6144000, 0, 3, 1),
   (11872896, 0, 3, 0),
   (128000, 0, 2, 5),
   (-90625, 0, 2, 4),
   (-6144000, 0, 2, 2),
   (14272896, 0, 2, 1),
   (-6388480, 0, 2, 0),
   (128000, 0, 1, 6),
   (-73750, 0, 1, 5),
   (-6144000, 0, 1, 3),
   (14272896, 0, 1, 2),
   (-9126400, 0, 1, 1),
   (-5583360, 0, 1, 0),
   (128000, 0, 0, 7),
   (-39375, 0, 0, 6),
   (-3072000, 0, 0, 4),
   (11872896, 0, 0, 3),
   (-6388480, 0, 0, 2),
   (-5583360, 0, 0, 1),
   (8933376, 0, 0, 0)]

def lowerBias (d h k : ℝ) :=
  boxEval lowerBiasData (boxPowers d) (boxPowers h) (boxPowers k) / 92160000

theorem lowerBiasLeaf1_1 :
    boxCheck lowerBiasData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem lowerBiasPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (3/4 : ℝ) (7/8)) :
    0 < lowerBias d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold lowerBias
  refine div_pos ?_ (by norm_num : (0:ℝ) < 92160000)
  refine box_sound ?_ ?_ ?_ lowerBiasLeaf1_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith

def lowerCrossData : List BoxTerm :=
  [(-125, 0, 7, 0),
   (-125, 0, 6, 1),
   (-125, 0, 5, 2),
   (-125, 0, 4, 3),
   (3000, 0, 4, 0),
   (-125, 0, 3, 4),
   (6000, 0, 3, 1),
   (-9954, 0, 3, 0),
   (-125, 0, 2, 5),
   (6000, 0, 2, 2),
   (-9954, 0, 2, 1),
   (-125, 0, 1, 6),
   (6000, 0, 1, 3),
   (-9954, 0, 1, 2),
   (-125, 0, 0, 7),
   (3000, 0, 0, 4),
   (-9954, 0, 0, 3),
   (34896, 0, 0, 0)]

def lowerCross (d h k : ℝ) :=
  boxEval lowerCrossData (boxPowers d) (boxPowers h) (boxPowers k) / 72000

theorem lowerCrossLeaf1_1 :
    boxCheck lowerCrossData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem lowerCrossPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (3/4 : ℝ) (7/8)) :
    0 < lowerCross d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold lowerCross
  refine div_pos ?_ (by norm_num : (0:ℝ) < 72000)
  refine box_sound ?_ ?_ ?_ lowerCrossLeaf1_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith

def upperRatioData : List BoxTerm :=
  [(-4, 6, 8, 0),
   (-8, 5, 8, 0),
   (-128, 5, 4, 0),
   (-12, 4, 8, 0),
   (192, 4, 5, 0),
   (192, 4, 4, 1),
   (-544, 4, 4, 0),
   (1024, 4, 0, 0),
   (-16, 3, 8, 0),
   (384, 3, 5, 0),
   (384, 3, 4, 1),
   (-1344, 3, 4, 0),
   (3072, 3, 1, 0),
   (-3072, 3, 0, 1),
   (2048, 3, 0, 0),
   (5, 2, 7, 0),
   (5, 2, 6, 1),
   (5, 2, 5, 2),
   (5, 2, 4, 3),
   (-120, 2, 4, 0),
   (5, 2, 3, 4),
   (-240, 2, 3, 1),
   (420, 2, 3, 0),
   (5, 2, 2, 5),
   (-240, 2, 2, 2),
   (420, 2, 2, 1),
   (5, 2, 1, 6),
   (192, 2, 1, 4),
   (-240, 2, 1, 3),
   (420, 2, 1, 2),
   (-12, 2, 0, 8),
   (5, 2, 0, 7),
   (192, 2, 0, 5),
   (-664, 2, 0, 4),
   (420, 2, 0, 3),
   (-896, 2, 0, 0),
   (-8, 1, 0, 8),
   (-128, 1, 0, 4),
   (-4, 0, 0, 8)]

def upperRatio (d h k : ℝ) :=
  boxEval upperRatioData (boxPowers d) (boxPowers h) (boxPowers k) / 9216

theorem upperRatioLeaf1_1 :
    boxCheck upperRatioData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem upperRatioPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (3/4 : ℝ) (7/8)) :
    0 < upperRatio d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold upperRatio
  refine div_pos ?_ (by norm_num : (0:ℝ) < 9216)
  refine box_sound ?_ ?_ ?_ upperRatioLeaf1_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith

def upperBiasData : List BoxTerm :=
  [(1024, 0, 7, 0),
   (1024, 0, 6, 1),
   (-315, 0, 6, 0),
   (1024, 0, 5, 2),
   (-590, 0, 5, 1),
   (1024, 0, 4, 3),
   (-725, 0, 4, 2),
   (-24576, 0, 4, 0),
   (1024, 0, 3, 4),
   (-580, 0, 3, 3),
   (-49152, 0, 3, 1),
   (99456, 0, 3, 0),
   (1024, 0, 2, 5),
   (-725, 0, 2, 4),
   (-49152, 0, 2, 2),
   (118656, 0, 2, 1),
   (-56000, 0, 2, 0),
   (1024, 0, 1, 6),
   (-590, 0, 1, 5),
   (-49152, 0, 1, 3),
   (118656, 0, 1, 2),
   (-80000, 0, 1, 1),
   (-61440, 0, 1, 0),
   (1024, 0, 0, 7),
   (-315, 0, 0, 6),
   (-24576, 0, 0, 4),
   (99456, 0, 0, 3),
   (-56000, 0, 0, 2),
   (-61440, 0, 0, 1),
   (98304, 0, 0, 0)]

def upperBias (d h k : ℝ) :=
  boxEval upperBiasData (boxPowers d) (boxPowers h) (boxPowers k) / 737280

theorem upperBiasLeaf1_1 :
    boxCheck upperBiasData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem upperBiasPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (3/4 : ℝ) (7/8)) :
    0 < upperBias d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold upperBias
  refine div_pos ?_ (by norm_num : (0:ℝ) < 737280)
  refine box_sound ?_ ?_ ?_ upperBiasLeaf1_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith

def upperCrossData : List BoxTerm :=
  [(-1, 0, 7, 0),
   (-1, 0, 6, 1),
   (-1, 0, 5, 2),
   (-1, 0, 4, 3),
   (24, 0, 4, 0),
   (-1, 0, 3, 4),
   (48, 0, 3, 1),
   (-84, 0, 3, 0),
   (-1, 0, 2, 5),
   (48, 0, 2, 2),
   (-84, 0, 2, 1),
   (-1, 0, 1, 6),
   (48, 0, 1, 3),
   (-84, 0, 1, 2),
   (-1, 0, 0, 7),
   (24, 0, 0, 4),
   (-84, 0, 0, 3),
   (384, 0, 0, 0)]

def upperCross (d h k : ℝ) :=
  boxEval upperCrossData (boxPowers d) (boxPowers h) (boxPowers k) / 576

theorem upperCrossLeaf1_1 :
    boxCheck upperCrossData (boxMatrix 9 10 10) (boxMatrix 6 7 8) (boxMatrix 6 7 8) = true := by
  decide +kernel

theorem upperCrossPos1 {d h k : ℝ}
    (h0 : d ∈ Icc (9/10 : ℝ) (1/1))
    (h1 : h ∈ Icc (3/4 : ℝ) (7/8))
    (h2 : k ∈ Icc (3/4 : ℝ) (7/8)) :
    0 < upperCross d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold upperCross
  refine div_pos ?_ (by norm_num : (0:ℝ) < 576)
  refine box_sound ?_ ?_ ?_ upperCrossLeaf1_1
  · apply box_matrix_test 9 10 10 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith
  · apply box_matrix_test 6 7 8 <;> norm_num <;> linarith

#print axioms lowerRatioData
#print axioms lowerRatio
#print axioms lowerRatioLeaf1_1
#print axioms lowerRatioPos1
#print axioms lowerBiasData
#print axioms lowerBias
#print axioms lowerBiasLeaf1_1
#print axioms lowerBiasPos1
#print axioms lowerCrossData
#print axioms lowerCross
#print axioms lowerCrossLeaf1_1
#print axioms lowerCrossPos1
#print axioms upperRatioData
#print axioms upperRatio
#print axioms upperRatioLeaf1_1
#print axioms upperRatioPos1
#print axioms upperBiasData
#print axioms upperBias
#print axioms upperBiasLeaf1_1
#print axioms upperBiasPos1
#print axioms upperCrossData
#print axioms upperCross
#print axioms upperCrossLeaf1_1
#print axioms upperCrossPos1

end
end MaisO51
