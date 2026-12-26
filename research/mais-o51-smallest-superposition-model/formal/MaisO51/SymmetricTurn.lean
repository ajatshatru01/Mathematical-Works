import MaisO51.NaturalBoxes
import MaisO51.FourShape

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

def symCurveData : List BoxTerm :=
  [(2, 6, 7, 0),
   (-35, 6, 6, 0),
   (30, 6, 4, 0),
   (24, 6, 2, 0),
   (-26, 5, 7, 0),
   (308, 5, 6, 0),
   (-888, 5, 5, 0),
   (1856, 5, 4, 0),
   (-2370, 5, 3, 0),
   (1786, 5, 2, 0),
   (-720, 5, 1, 0),
   (252, 5, 0, 0),
   (132, 4, 7, 0),
   (-1206, 4, 6, 0),
   (4164, 4, 5, 0),
   (-8552, 4, 4, 0),
   (10770, 4, 3, 0),
   (-8236, 4, 2, 0),
   (3120, 4, 1, 0),
   (-1128, 4, 0, 0),
   (-84, 3, 7, 0),
   (840, 3, 6, 0),
   (-3360, 3, 5, 0),
   (7170, 3, 4, 0),
   (-9600, 3, 3, 0),
   (7740, 3, 2, 0),
   (-3000, 3, 1, 0),
   (1452, 3, 0, 0),
   (-108, 2, 7, 0),
   (984, 2, 6, 0),
   (-3024, 2, 5, 0),
   (5958, 2, 4, 0),
   (-7110, 2, 3, 0),
   (5736, 2, 2, 0),
   (-3024, 2, 1, 0),
   (324, 2, 0, 0),
   (468, 1, 7, 0),
   (-3744, 1, 6, 0),
   (12852, 1, 5, 0),
   (-25956, 1, 4, 0),
   (32310, 1, 3, 0),
   (-25968, 1, 2, 0),
   (13104, 1, 1, 0),
   (-3384, 1, 0, 0),
   (-360, 0, 7, 0),
   (2880, 0, 6, 0),
   (-10080, 0, 5, 0),
   (20160, 0, 4, 0),
   (-25200, 0, 3, 0),
   (21240, 0, 2, 0),
   (-11880, 0, 1, 0),
   (3384, 0, 0, 0)]

def symCurve (d h k : ℝ) :=
  boxEval symCurveData (boxPowers d) (boxPowers h) (boxPowers k) / 108

theorem symCurveLeaf1_1 :
    natBoxCheck symCurveData (boxMatrix 0 1 2) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem symCurvePos1 {d h k : ℝ}
    (h0 : d ∈ Icc (0/1 : ℝ) (1/2))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < symCurve d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold symCurve
  refine div_pos ?_ (by norm_num : (0:ℝ) < 108)
  refine box_sound ?_ ?_ ?_ (natBox_valid symCurveLeaf1_1)
  · apply box_matrix_test 0 1 2 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

theorem symCurveLeaf2_1 :
    natBoxCheck symCurveData (boxMatrix 4 5 8) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem symCurvePos2 {d h k : ℝ}
    (h0 : d ∈ Icc (1/2 : ℝ) (5/8))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < symCurve d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold symCurve
  refine div_pos ?_ (by norm_num : (0:ℝ) < 108)
  refine box_sound ?_ ?_ ?_ (natBox_valid symCurveLeaf2_1)
  · apply box_matrix_test 4 5 8 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

theorem symCurveLeaf3_1 :
    natBoxCheck symCurveData (boxMatrix 5 6 8) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem symCurvePos3 {d h k : ℝ}
    (h0 : d ∈ Icc (5/8 : ℝ) (3/4))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < symCurve d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold symCurve
  refine div_pos ?_ (by norm_num : (0:ℝ) < 108)
  refine box_sound ?_ ?_ ?_ (natBox_valid symCurveLeaf3_1)
  · apply box_matrix_test 5 6 8 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith

theorem symCurveLeaf4_1 :
    natBoxCheck symCurveData (boxMatrix 3 4 4) (boxMatrix 0 1 1) (boxMatrix 0 1 1) = true := by
  decide +kernel

theorem symCurvePos4 {d h k : ℝ}
    (h0 : d ∈ Icc (3/4 : ℝ) (1/1))
    (h1 : h ∈ Icc (0/1 : ℝ) (1/1))
    (h2 : k ∈ Icc (0/1 : ℝ) (1/1)) :
    0 < symCurve d h k := by
  obtain ⟨a,b⟩ := h0
  obtain ⟨c,e⟩ := h1
  obtain ⟨f,g⟩ := h2
  unfold symCurve
  refine div_pos ?_ (by norm_num : (0:ℝ) < 108)
  refine box_sound ?_ ?_ ?_ (natBox_valid symCurveLeaf4_1)
  · apply box_matrix_test 3 4 4 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith
  · apply box_matrix_test 0 1 1 <;> norm_num <;> linarith


def symmetricA (q x : ℝ) :=
  (-q^2*x^4 + 4*q^2*x^3 + -6*q^2 + -4*q*x^3 + 8*q + 12*x^2 + -24*x + 12) / 12

def symmetricB (q x : ℝ) :=
  (q^2*x^4 + -6*q^2 + -12*q*x + 20*q) / 12

def slopeA (q x : ℝ) :=
  (-q^2*x^3 + 3*q^2*x^2 + -3*q*x^2 + 6*x + -6) / 3

def slopeB (q x : ℝ) :=
  (q^2*x^3 + -3*q) / 3

def secondA (q x : ℝ) :=
  (-q^2*x^2 + 2*q^2*x + -2*q*x + 2) / 1

def secondB (q x : ℝ) :=
  (q^2*x^2) / 1

def turnW (q x : ℝ) :=
  (-4*q^4*x^9 + 15*q^4*x^8 + -18*q^4*x^4 + -15*q^3*x^8 + 15*q^3*x^6 + -90*q^3*x^5 + 78*q^3*x^4 + 54*q^3*x^2 + -108*q^3*x + 36*q^2*x^7 + -42*q^2*x^6 + 90*q^2*x^5 + -60*q^2*x^4 + -180*q^2*x^2 + 468*q^2*x + -270*q*x^4 + 600*q*x^3 + -252*q*x^2 + -360*q*x + -108*q + 144) / 108

def turnD (q x : ℝ) :=
  (-6*q^4*x^8 + 20*q^4*x^7 + -12*q^4*x^3 + -20*q^3*x^7 + 15*q^3*x^5 + -75*q^3*x^4 + 52*q^3*x^3 + 18*q^3*x + -18*q^3 + 42*q^2*x^6 + -42*q^2*x^5 + 75*q^2*x^4 + -40*q^2*x^3 + -60*q^2*x + 78*q^2 + -180*q*x^3 + 300*q*x^2 + -84*q*x + -60*q) / 18

theorem symCurve_pos {q x : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < symCurve q x 0 := by
  have hh : x ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hx.1.le,hx.2.le⟩
  have hz : (0:ℝ) ∈ Icc (0/1:ℝ) (1/1) := by norm_num
  rcases le_total q (1/2) with e|e
  · exact symCurvePos1 ⟨by simpa using hq.1.le,e⟩ hh hz
  rcases le_total q (5/8) with f|f
  · exact symCurvePos2 ⟨e,f⟩ hh hz
  rcases le_total q (3/4) with g|g
  · exact symCurvePos3 ⟨f,g⟩ hh hz
  exact symCurvePos4 ⟨g,by simpa using hq.2.le⟩ hh hz

theorem sym_turn_neg {q x : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    (1+q^3/3*(1-x^2))*turnD q x + 3*q^3*x*turnW q x < 0 := by
  have e : (1+q^3/3*(1-x^2))*turnD q x + 3*q^3*x*turnW q x =
      -q*(x*symCurve q x 0 + (1-q)*(10-3*q)*(q^3+3)/9*(1-x)^8 +
      5*q^5*(1-q)/108*x^7*(1-x)^2) := by
    norm_num [turnW,turnD,symCurve,symCurveData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      mul_one]
    ring
  rw [e]
  have a := hq.1
  have b := sub_pos.mpr hq.2
  have c : 0 < 10-3*q := by linarith
  have d := hx.1
  have h := symCurve_pos hq hx
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos a) (by positivity)

#print axioms symCurveData
#print axioms symCurve
#print axioms symCurveLeaf1_1
#print axioms symCurvePos1
#print axioms symCurveLeaf2_1
#print axioms symCurvePos2
#print axioms symCurveLeaf3_1
#print axioms symCurvePos3
#print axioms symCurveLeaf4_1
#print axioms symCurvePos4
#print axioms symmetricA
#print axioms symmetricB
#print axioms slopeA
#print axioms slopeB
#print axioms secondA
#print axioms secondB
#print axioms turnW
#print axioms turnD
#print axioms symCurve_pos
#print axioms sym_turn_neg

end
end MaisO51
