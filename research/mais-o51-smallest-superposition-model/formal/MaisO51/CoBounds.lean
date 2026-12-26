import MaisO51.CoCurvatureData
import MaisO51.CoPolynomial
import MaisO51.FourCurvature

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def coH11 (d h k : ℝ) :=
  (13/100*13/100*coXX d h k + 13/100*1*coXY d h k + 1*13/100*coXY d h k + 1*1*coYY d h k)/2

def coH12 (d h k : ℝ) :=
  (13/100*(-103/100)*coXX d h k + 13/100*(25/100)*coXY d h k + 13/100*1*coXZ d h k + 1*(-103/100)*coXY d h k + 1*(25/100)*coYY d h k + 1*1*coYZ d h k)/2

def coH22 (d h k : ℝ) :=
  ((-103/100)*(-103/100)*coXX d h k + (-103/100)*(25/100)*coXY d h k + (-103/100)*1*coXZ d h k + (25/100)*(-103/100)*coXY d h k + (25/100)*(25/100)*coYY d h k + (25/100)*1*coYZ d h k + 1*(-103/100)*coXZ d h k + 1*(25/100)*coYZ d h k + 1*1*coZZ d h k)/2

def coH00 (d h k : ℝ) :=
  (1*1*coXX d h k)/2

def coH01 (d h k : ℝ) :=
  (1*13/100*coXX d h k + 1*1*coXY d h k)/2

def coH02 (d h k : ℝ) :=
  (1*(-103/100)*coXX d h k + 1*(25/100)*coXY d h k + 1*1*coXZ d h k)/2

theorem co_bounds {d h k : ℝ} (hb : coBox d h k) :
    (45/1000) < coH00 d h k ∧
    -(7/1000) < coH01 d h k ∧
    -(7/1000) < -coH01 d h k ∧
    -(5/1000) < coH02 d h k ∧
    -(5/1000) < -coH02 d h k ∧
    (190/1000) < coH11 d h k ∧
    -(9/1000) < coH12 d h k ∧
    -(9/1000) < -coH12 d h k ∧
    (13/1000) < coH22 d h k := by
  obtain ⟨hd,hh,hk⟩ := hb
  have a : d ∈ Icc (77/100:ℝ) (79/100) := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  have b : h ∈ Icc (17/20:ℝ) (87/100) := ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have e : k ∈ Icc (191/200:ℝ) (49/50) := ⟨by linarith [hk.1],by linarith [hk.2]⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have eq : coW00 d h k = coH00 d h k - ((45/1000)) := by
      norm_num [coW00,coW00Data,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH00,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW00Pos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW01P d h k = coH01 d h k - (-(7/1000)) := by
      norm_num [coW01P,coW01PData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH01,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW01PPos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW01N d h k = -coH01 d h k - (-(7/1000)) := by
      norm_num [coW01N,coW01NData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH01,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW01NPos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW02P d h k = coH02 d h k - (-(5/1000)) := by
      norm_num [coW02P,coW02PData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH02,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW02PPos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW02N d h k = -coH02 d h k - (-(5/1000)) := by
      norm_num [coW02N,coW02NData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH02,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW02NPos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW11 d h k = coH11 d h k - ((190/1000)) := by
      norm_num [coW11,coW11Data,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH11,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW11Pos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW12P d h k = coH12 d h k - (-(9/1000)) := by
      norm_num [coW12P,coW12PData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH12,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW12PPos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW12N d h k = -coH12 d h k - (-(9/1000)) := by
      norm_num [coW12N,coW12NData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH12,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW12NPos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0
  · have eq : coW22 d h k = coH22 d h k - ((13/1000)) := by
      norm_num [coW22,coW22Data,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      coH22,coXX,coXY,coXZ,coYY,coYZ,coZZ]
      ring
    have h0 := coW22Pos1 a b e
    rw [eq] at h0
    exact sub_pos.mp h0

#print axioms coH11
#print axioms coH12
#print axioms coH22
#print axioms coH00
#print axioms coH01
#print axioms coH02
#print axioms co_bounds

end
end MaisO51
