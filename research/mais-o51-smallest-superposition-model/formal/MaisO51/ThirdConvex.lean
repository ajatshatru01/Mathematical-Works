import MaisO51.ThirdLowData
import MaisO51.ThirdHighData
import MaisO51.ThirdDeriv
import MaisO51.FourCurvature

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def tWXX (d h k m : ℝ) :=
  thirdXX d h k m

def tWYY (d h k m : ℝ) :=
  thirdYY d h k m - 2/3*thirdXY d h k m + 1/9*thirdXX d h k m

def tWZZ (d h k m : ℝ) :=
  thirdZZ d h k m + (29/100)^2*thirdXX d h k m + 1/100*thirdYY d h k m - 29/500*thirdXY d h k m + 29/50*thirdXZ d h k m - 1/5*thirdYZ d h k m

def tWXY (d h k m : ℝ) :=
  thirdXY d h k m - thirdXX d h k m/3

def tWXZ (d h k m : ℝ) :=
  thirdXZ d h k m + 29/100*thirdXX d h k m - 1/10*thirdXY d h k m

def tWYZ (d h k m : ℝ) :=
  thirdYZ d h k m - 29/300*thirdXX d h k m + (29/100+1/30)*thirdXY d h k m - thirdXZ d h k m/3 - thirdYY d h k m/10

theorem tl_curvature {d h k : ℝ} (hb : thirdBox d h k) :
    11000/10000 < tWXX d h k (10949/100000) ∧
    1100/10000 < tWYY d h k (10949/100000) ∧
    14/10000 < tWZZ d h k (10949/100000) ∧
    -60/10000 < tWXY d h k (10949/100000) ∧
    -60/10000 < -tWXY d h k (10949/100000) ∧
    -110/10000 < tWXZ d h k (10949/100000) ∧
    -110/10000 < -tWXZ d h k (10949/100000) ∧
    -35/10000 < tWYZ d h k (10949/100000) ∧
    -35/10000 < -tWYZ d h k (10949/100000) := by
  obtain ⟨hd,hh,hk⟩ := hb
  have h0 := tlXXPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e0 : tlXX d h k = tWXX d h k (10949/100000) - (11000)/10000 := by
    norm_num [tlXX,tlXXData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXX,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e0,sub_pos] at h0
  have h1 := tlYYPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e1 : tlYY d h k = tWYY d h k (10949/100000) - (1100)/10000 := by
    norm_num [tlYY,tlYYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWYY,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e1,sub_pos] at h1
  have h2 := tlZZPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e2 : tlZZ d h k = tWZZ d h k (10949/100000) - (14)/10000 := by
    norm_num [tlZZ,tlZZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWZZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e2,sub_pos] at h2
  have h3 := tlXYPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e3 : tlXY d h k = tWXY d h k (10949/100000) - (-60)/10000 := by
    norm_num [tlXY,tlXYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXY,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e3,sub_pos] at h3
  have h4 := tlXYHiPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e4 : tlXYHi d h k = -tWXY d h k (10949/100000) - (-60)/10000 := by
    norm_num [tlXYHi,tlXYHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXY,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e4,sub_pos] at h4
  have h5 := tlXZPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e5 : tlXZ d h k = tWXZ d h k (10949/100000) - (-110)/10000 := by
    norm_num [tlXZ,tlXZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e5,sub_pos] at h5
  have h6 := tlXZHiPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e6 : tlXZHi d h k = -tWXZ d h k (10949/100000) - (-110)/10000 := by
    norm_num [tlXZHi,tlXZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e6,sub_pos] at h6
  have h7 := tlYZPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e7 : tlYZ d h k = tWYZ d h k (10949/100000) - (-35)/10000 := by
    norm_num [tlYZ,tlYZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWYZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e7,sub_pos] at h7
  have h8 := tlYZHiPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e8 : tlYZHi d h k = -tWYZ d h k (10949/100000) - (-35)/10000 := by
    norm_num [tlYZHi,tlYZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWYZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e8,sub_pos] at h8
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

theorem tu_curvature {d h k : ℝ} (hb : thirdBox d h k) :
    11000/10000 < tWXX d h k (10949195/100000000) ∧
    1100/10000 < tWYY d h k (10949195/100000000) ∧
    14/10000 < tWZZ d h k (10949195/100000000) ∧
    -60/10000 < tWXY d h k (10949195/100000000) ∧
    -60/10000 < -tWXY d h k (10949195/100000000) ∧
    -110/10000 < tWXZ d h k (10949195/100000000) ∧
    -110/10000 < -tWXZ d h k (10949195/100000000) ∧
    -35/10000 < tWYZ d h k (10949195/100000000) ∧
    -35/10000 < -tWYZ d h k (10949195/100000000) := by
  obtain ⟨hd,hh,hk⟩ := hb
  have h0 := tuXXPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e0 : tuXX d h k = tWXX d h k (10949195/100000000) - (11000)/10000 := by
    norm_num [tuXX,tuXXData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXX,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e0,sub_pos] at h0
  have h1 := tuYYPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e1 : tuYY d h k = tWYY d h k (10949195/100000000) - (1100)/10000 := by
    norm_num [tuYY,tuYYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWYY,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e1,sub_pos] at h1
  have h2 := tuZZPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e2 : tuZZ d h k = tWZZ d h k (10949195/100000000) - (14)/10000 := by
    norm_num [tuZZ,tuZZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWZZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e2,sub_pos] at h2
  have h3 := tuXYPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e3 : tuXY d h k = tWXY d h k (10949195/100000000) - (-60)/10000 := by
    norm_num [tuXY,tuXYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXY,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e3,sub_pos] at h3
  have h4 := tuXYHiPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e4 : tuXYHi d h k = -tWXY d h k (10949195/100000000) - (-60)/10000 := by
    norm_num [tuXYHi,tuXYHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXY,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e4,sub_pos] at h4
  have h5 := tuXZPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e5 : tuXZ d h k = tWXZ d h k (10949195/100000000) - (-110)/10000 := by
    norm_num [tuXZ,tuXZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e5,sub_pos] at h5
  have h6 := tuXZHiPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e6 : tuXZHi d h k = -tWXZ d h k (10949195/100000000) - (-110)/10000 := by
    norm_num [tuXZHi,tuXZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWXZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e6,sub_pos] at h6
  have h7 := tuYZPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e7 : tuYZ d h k = tWYZ d h k (10949195/100000000) - (-35)/10000 := by
    norm_num [tuYZ,tuYZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWYZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e7,sub_pos] at h7
  have h8 := tuYZHiPos1 (d:=d) (h:=h) (k:=k) (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using hd)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using hh) hk
  have e8 : tuYZHi d h k = -tWYZ d h k (10949195/100000000) - (-35)/10000 := by
    norm_num [tuYZHi,tuYZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tWYZ,thirdXX,thirdXY,thirdXZ,thirdYY,thirdYZ,thirdZZ]
    ring
  rw [e8,sub_pos] at h8
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

def tQuad (d h k m u v w : ℝ) :=
  (tWXX d h k m*u+tWXY d h k m*v+tWXZ d h k m*w)*u+
  (tWXY d h k m*u+tWYY d h k m*v+tWYZ d h k m*w)*v+
  (tWXZ d h k m*u+tWYZ d h k m*v+tWZZ d h k m*w)*w

theorem third_quad_bound {d h k m u v w : ℝ} (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hb : 11000/10000 < tWXX d h k m ∧ 1100/10000 < tWYY d h k m ∧
      14/10000 < tWZZ d h k m ∧ -60/10000 < tWXY d h k m ∧
      -60/10000 < -tWXY d h k m ∧ -110/10000 < tWXZ d h k m ∧
      -110/10000 < -tWXZ d h k m ∧ -35/10000 < tWYZ d h k m ∧
      -35/10000 < -tWYZ d h k m) : 0 < tQuad d h k m u v w := by
  obtain ⟨a,b,c,r,s,e,f,g,j⟩ := hb
  have p := four_cross_bound (c:=60/10000) (t:=1)
    (by linarith only [r] : -(60/10000) < tWXY d h k m) (by linarith only [s]) u v
  have q := four_cross_bound (c:=110/10000) (t:=40)
    (by linarith only [e] : -(110/10000) < tWXZ d h k m) (by linarith only [f]) u w
  have l := four_cross_bound (c:=35/10000) (t:=10)
    (by linarith only [g] : -(35/10000) < tWYZ d h k m) (by linarith only [j]) v w
  have h : 0 < u^2+v^2+w^2 := by
    rcases hn with hn|hn|hn <;> nlinarith [sq_pos_of_ne_zero hn]
  unfold tQuad
  linarith only [h,p,q,l,sq_nonneg u,sq_nonneg v,sq_nonneg w,
    mul_le_mul_of_nonneg_right a.le (sq_nonneg u),
    mul_le_mul_of_nonneg_right b.le (sq_nonneg v),
    mul_le_mul_of_nonneg_right c.le (sq_nonneg w)]

theorem transformed_curve {d h k m u v w : ℝ} (hx : thirdBox d h k)
    (hm : m ∈ Icc (10949/100000:ℝ) (10949195/100000000)) (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    0 < tQuad d h k m u v w := by
  have lo := third_quad_bound hn (tl_curvature hx)
  have hi := third_quad_bound hn (tu_curvature hx)
  have e : (10949195/100000000-10949/100000)*tQuad d h k m u v w =
      (10949195/100000000-m)*tQuad d h k (10949/100000) u v w +
      (m-10949/100000)*tQuad d h k (10949195/100000000) u v w := by
    unfold tQuad tWXX tWYY tWZZ tWXY tWXZ tWYZ thirdXX thirdXY thirdXZ thirdYY thirdYZ thirdZZ
    ring
  rcases hm.1.eq_or_lt with he|he
  · rw [← he]; exact lo
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 10949195/100000000-10949/100000 by norm_num)
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hm.2) lo.le)
    (mul_pos (sub_pos.mpr he) hi)

def thirdQuad (d h k m u v w : ℝ) :=
  (thirdXX d h k m*u+thirdXY d h k m*v+thirdXZ d h k m*w)*u+
  (thirdXY d h k m*u+thirdYY d h k m*v+thirdYZ d h k m*w)*v+
  (thirdXZ d h k m*u+thirdYZ d h k m*v+thirdZZ d h k m*w)*w


theorem third_curve {d h k m u v w : ℝ} (hx : thirdBox d h k)
    (hm : m ∈ Icc (10949/100000:ℝ) (10949195/100000000)) (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    0 < thirdQuad d h k m u v w := by
  let b := v+w/10
  let a := u+b/3-29*w/100
  have he : thirdQuad d h k m u v w = tQuad d h k m a b w := by
    unfold thirdQuad tQuad a b tWXX tWXY tWXZ tWYY tWYZ tWZZ
    ring
  rw [he]
  apply transformed_curve hx hm
  by_contra! e
  obtain ⟨ea,eb,ew⟩ := e
  unfold a at ea
  unfold b at ea eb
  rcases hn with hn|hn|hn <;> apply hn <;> linarith

theorem thirdUnique {d h k a b c m : ℝ} (hx : thirdBox d h k) (hy : thirdBox a b c)
    (hm : m ∈ Icc (10949/100000:ℝ) (10949195/100000000))
    (he : ∀ r s z, thirdBox r s z → 0 ≤ thirdValue r s z m)
    (hx' : thirdValue d h k m ≤ 0) (hy' : thirdValue a b c m ≤ 0) : d = a ∧ h = b ∧ k = c := by
  by_contra hn
  let u := a-d
  let v := b-h
  let w := c-k
  have hv : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra! e
    exact hn ⟨(sub_eq_zero.mp e.1).symm,(sub_eq_zero.mp e.2.1).symm,(sub_eq_zero.mp e.2.2).symm⟩
  let D := fun t : ℝ => d+t*u
  let H := fun t : ℝ => h+t*v
  let K := fun t : ℝ => k+t*w
  have dh (t : ℝ) : HasDerivAt D u t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const u).const_add d)
  have hh (t : ℝ) : HasDerivAt H v t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add h)
  have hk (t : ℝ) : HasDerivAt K w t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const w).const_add k)
  have box (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : thirdBox (D t) (H t) (K t) := by
    have aux {x y l r : ℝ} (h0 : x ∈ Icc l r) (h1 : y ∈ Icc l r) :
        x+t*(y-x) ∈ Icc l r := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.1),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.2),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.2)]
    exact ⟨aux hx.1 hy.1,aux hx.2.1 hy.2.1,aux hx.2.2 hy.2.2⟩
  let f := fun t => thirdValue (D t) (H t) (K t) m
  have hf : StrictConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (thirdValue_deriv (dh t) (hh t) (hk t) m).continuousAt).continuousOn
    intro t ht
    have e : deriv f = fun x => thirdX (D x) (H x) (K x) m*u+thirdY (D x) (H x) (K x) m*v+thirdZ (D x) (H x) (K x) m*w :=
      funext fun x => (thirdValue_deriv (dh x) (hh x) (hk x) m).deriv
    change 0 < deriv (deriv f) t
    rw [e,((((thirdX_deriv (dh t) (hh t) (hk t) m).mul_const u).add
      ((thirdY_deriv (dh t) (hh t) (hk t) m).mul_const v)).add
      ((thirdZ_deriv (dh t) (hh t) (hk t) m).mul_const w)).deriv]
    exact third_curve (box t ht) hm hv
  have h0 : f 0 ≤ 0 := by simpa [f,D,H,K] using hx'
  have h1 : f 1 ≤ 0 := by simpa [f,D,H,K,u,v,w] using hy'
  have hp := hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  norm_num at hp
  have hn' : 0 ≤ f (1/2) := he _ _ _ (box (1/2) (by norm_num))
  linarith

#print axioms tWXX
#print axioms tWYY
#print axioms tWZZ
#print axioms tWXY
#print axioms tWXZ
#print axioms tWYZ
#print axioms tl_curvature
#print axioms tu_curvature
#print axioms tQuad
#print axioms third_quad_bound
#print axioms transformed_curve
#print axioms thirdQuad
#print axioms third_curve
#print axioms thirdUnique

end
end MaisO51
