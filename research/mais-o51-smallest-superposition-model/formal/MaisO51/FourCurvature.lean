import MaisO51.FourPolynomial
import MaisO51.FourLowData
import MaisO51.FourHighData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem fl_curvature {d h k : ℝ} (hd : d ∈ Icc (13/20:ℝ) (37/50))
    (hh : h ∈ Icc (49/50:ℝ) 1) (hk : k ∈ Icc (13/20:ℝ) (81/100)) :
    38/10000 < fourXX d h k (103/10000) ∧
    1500/10000 < fourYY d h k (103/10000) ∧
    31/10000 < fourZZ d h k (103/10000) ∧
    -73/10000 < fourXY d h k (103/10000) ∧
    -73/10000 < -fourXY d h k (103/10000) ∧
    -18/10000 < fourXZ d h k (103/10000) ∧
    -18/10000 < -fourXZ d h k (103/10000) ∧
    -22/10000 < fourYZ d h k (103/10000) ∧
    -22/10000 < -fourYZ d h k (103/10000) := by
  have hu : h ∈ Icc (49/50:ℝ) (1/1) := by simpa using hh
  have h0 := flXXPos1 hd hu hk
  have e0 : flXX d h k = fourXX d h k (103/10000) - (38)/10000 := by
    norm_num [flXX,flXXData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXX]
    ring
  rw [e0,sub_pos] at h0
  have h1 := flYYPos1 hd hu hk
  have e1 : flYY d h k = fourYY d h k (103/10000) - (1500)/10000 := by
    norm_num [flYY,flYYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourYY]
    ring
  rw [e1,sub_pos] at h1
  have h2 := flZZPos1 hd hu hk
  have e2 : flZZ d h k = fourZZ d h k (103/10000) - (31)/10000 := by
    norm_num [flZZ,flZZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourZZ]
    ring
  rw [e2,sub_pos] at h2
  have h3 := flXYPos1 hd hu hk
  have e3 : flXY d h k = fourXY d h k (103/10000) - (-73)/10000 := by
    norm_num [flXY,flXYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXY]
    ring
  rw [e3,sub_pos] at h3
  have h4 := flXYHiPos1 hd hu hk
  have e4 : flXYHi d h k = -fourXY d h k (103/10000) - (-73)/10000 := by
    norm_num [flXYHi,flXYHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXY]
    ring
  rw [e4,sub_pos] at h4
  have h5 := flXZPos1 hd hu hk
  have e5 : flXZ d h k = fourXZ d h k (103/10000) - (-18)/10000 := by
    norm_num [flXZ,flXZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXZ]
    ring
  rw [e5,sub_pos] at h5
  have h6 := flXZHiPos1 hd hu hk
  have e6 : flXZHi d h k = -fourXZ d h k (103/10000) - (-18)/10000 := by
    norm_num [flXZHi,flXZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXZ]
    ring
  rw [e6,sub_pos] at h6
  have h7 := flYZPos1 hd hu hk
  have e7 : flYZ d h k = fourYZ d h k (103/10000) - (-22)/10000 := by
    norm_num [flYZ,flYZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourYZ]
    ring
  rw [e7,sub_pos] at h7
  have h8 := flYZHiPos1 hd hu hk
  have e8 : flYZHi d h k = -fourYZ d h k (103/10000) - (-22)/10000 := by
    norm_num [flYZHi,flYZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourYZ]
    ring
  rw [e8,sub_pos] at h8
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

theorem fu_curvature {d h k : ℝ} (hd : d ∈ Icc (13/20:ℝ) (37/50))
    (hh : h ∈ Icc (49/50:ℝ) 1) (hk : k ∈ Icc (13/20:ℝ) (81/100)) :
    38/10000 < fourXX d h k (10364756/1000000000) ∧
    1500/10000 < fourYY d h k (10364756/1000000000) ∧
    31/10000 < fourZZ d h k (10364756/1000000000) ∧
    -73/10000 < fourXY d h k (10364756/1000000000) ∧
    -73/10000 < -fourXY d h k (10364756/1000000000) ∧
    -18/10000 < fourXZ d h k (10364756/1000000000) ∧
    -18/10000 < -fourXZ d h k (10364756/1000000000) ∧
    -22/10000 < fourYZ d h k (10364756/1000000000) ∧
    -22/10000 < -fourYZ d h k (10364756/1000000000) := by
  have hu : h ∈ Icc (49/50:ℝ) (1/1) := by simpa using hh
  have h0 := fuXXPos1 hd hu hk
  have e0 : fuXX d h k = fourXX d h k (10364756/1000000000) - (38)/10000 := by
    norm_num [fuXX,fuXXData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXX]
    ring
  rw [e0,sub_pos] at h0
  have h1 := fuYYPos1 hd hu hk
  have e1 : fuYY d h k = fourYY d h k (10364756/1000000000) - (1500)/10000 := by
    norm_num [fuYY,fuYYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourYY]
    ring
  rw [e1,sub_pos] at h1
  have h2 := fuZZPos1 hd hu hk
  have e2 : fuZZ d h k = fourZZ d h k (10364756/1000000000) - (31)/10000 := by
    norm_num [fuZZ,fuZZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourZZ]
    ring
  rw [e2,sub_pos] at h2
  have h3 := fuXYPos1 hd hu hk
  have e3 : fuXY d h k = fourXY d h k (10364756/1000000000) - (-73)/10000 := by
    norm_num [fuXY,fuXYData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXY]
    ring
  rw [e3,sub_pos] at h3
  have h4 := fuXYHiPos1 hd hu hk
  have e4 : fuXYHi d h k = -fourXY d h k (10364756/1000000000) - (-73)/10000 := by
    norm_num [fuXYHi,fuXYHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXY]
    ring
  rw [e4,sub_pos] at h4
  have h5 := fuXZPos1 hd hu hk
  have e5 : fuXZ d h k = fourXZ d h k (10364756/1000000000) - (-18)/10000 := by
    norm_num [fuXZ,fuXZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXZ]
    ring
  rw [e5,sub_pos] at h5
  have h6 := fuXZHiPos1 hd hu hk
  have e6 : fuXZHi d h k = -fourXZ d h k (10364756/1000000000) - (-18)/10000 := by
    norm_num [fuXZHi,fuXZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourXZ]
    ring
  rw [e6,sub_pos] at h6
  have h7 := fuYZPos1 hd hu hk
  have e7 : fuYZ d h k = fourYZ d h k (10364756/1000000000) - (-22)/10000 := by
    norm_num [fuYZ,fuYZData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourYZ]
    ring
  rw [e7,sub_pos] at h7
  have h8 := fuYZHiPos1 hd hu hk
  have e8 : fuYZHi d h k = -fourYZ d h k (10364756/1000000000) - (-22)/10000 := by
    norm_num [fuYZHi,fuYZHiData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fourYZ]
    ring
  rw [e8,sub_pos] at h8
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

def fourBox (d h k : ℝ) :=
  d ∈ Icc (13/20:ℝ) (37/50) ∧ h ∈ Icc (49/50:ℝ) 1 ∧ k ∈ Icc (13/20:ℝ) (81/100)

def fourQuad (d h k m u v w : ℝ) :=
  (fourXX d h k m*u+fourXY d h k m*v+fourXZ d h k m*w)*u+
  (fourXY d h k m*u+fourYY d h k m*v+fourYZ d h k m*w)*v+
  (fourXZ d h k m*u+fourYZ d h k m*v+fourZZ d h k m*w)*w

theorem four_cross_bound {x c t : ℝ}
    (hl : -c < x) (hu : -c < -x) (u v : ℝ) :
    0 ≤ c*((t*u)^2+v^2)+2*x*t*u*v := by
  have h := mul_nonneg (show 0 ≤ c+x by linarith) (sq_nonneg (t*u+v))
  have h' := mul_nonneg (show 0 ≤ c-x by linarith) (sq_nonneg (t*u-v))
  linarith only [h,h']

theorem four_quad_bound {d h k m u v w : ℝ} (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0)
    (hb : 38/10000 < fourXX d h k m ∧ 1500/10000 < fourYY d h k m ∧
      31/10000 < fourZZ d h k m ∧ -73/10000 < fourXY d h k m ∧
      -73/10000 < -fourXY d h k m ∧ -18/10000 < fourXZ d h k m ∧
      -18/10000 < -fourXZ d h k m ∧ -22/10000 < fourYZ d h k m ∧
      -22/10000 < -fourYZ d h k m) : 0 < fourQuad d h k m u v w := by
  obtain ⟨a,b,c,r,s,e,f,g,j⟩ := hb
  have p := four_cross_bound (c:=73/10000) (t:=1/10)
    (by linarith only [r] : -(73/10000) < fourXY d h k m) (by linarith only [s]) u v
  have q := four_cross_bound (c:=18/10000) (t:=1)
    (by linarith only [e] : -(18/10000) < fourXZ d h k m) (by linarith only [f]) u w
  have l := four_cross_bound (c:=22/10000) (t:=10)
    (by linarith only [g] : -(22/10000) < fourYZ d h k m) (by linarith only [j]) v w
  have hpos : 0 < u^2+v^2+w^2 := by
    rcases hn with hn|hn|hn <;> nlinarith [sq_pos_of_ne_zero hn]
  unfold fourQuad
  linarith only [hpos,p,q,l,sq_nonneg u,sq_nonneg v,sq_nonneg w,
    mul_le_mul_of_nonneg_right a.le (sq_nonneg u),
    mul_le_mul_of_nonneg_right b.le (sq_nonneg v),
    mul_le_mul_of_nonneg_right c.le (sq_nonneg w)]

theorem four_curve {d h k m u v w : ℝ} (hx : fourBox d h k)
    (hm : m ∈ Icc (103/10000:ℝ) (10364756/1000000000)) (hn : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    0 < fourQuad d h k m u v w := by
  have lo := four_quad_bound hn (fl_curvature hx.1 hx.2.1 hx.2.2)
  have hi := four_quad_bound hn (fu_curvature hx.1 hx.2.1 hx.2.2)
  have e : (10364756/1000000000-103/10000)*fourQuad d h k m u v w =
      (10364756/1000000000-m)*fourQuad d h k (103/10000) u v w +
      (m-103/10000)*fourQuad d h k (10364756/1000000000) u v w := by
    unfold fourQuad fourXX fourYY fourZZ fourXY fourXZ fourYZ
    ring
  rcases hm.1.eq_or_lt with he|he
  · rw [← he]; exact lo
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 10364756/1000000000-103/10000 by norm_num)
  rw [e]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hm.2) lo.le)
    (mul_pos (sub_pos.mpr he) hi)

#print axioms fl_curvature
#print axioms fu_curvature
#print axioms fourBox
#print axioms fourQuad
#print axioms four_cross_bound
#print axioms four_quad_bound
#print axioms four_curve

end
end MaisO51
