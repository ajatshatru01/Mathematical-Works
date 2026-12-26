import MaisO51.Participation
import MaisO51.Disappearance

namespace MaisO51
noncomputable section

def halfError (h : ℝ) := 5/64-h/8+3*h^2/32+h^3/12-h^4/64

def halfBound (I : ℝ) := 2*(min 1 I * (5/48) - (1+I)*(601309/12582912))

theorem half_loss {I l h : ℝ} (hi : 0 < I) (hl : 0 < l) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    loss ⟨1/2,I,l⟩ (scalePoint 1 (1-h) (1-h) 2) = (1+I)*halfError h+l/2 := by
  have hp : Admissible ⟨1/2,I,l⟩ := ⟨⟨by norm_num,by norm_num,hi⟩,hl⟩
  have hch : closedChamber (weakCode .common) 1 (-1) (1-(1-h)) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith
  obtain ⟨u,v⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) one_ne_zero hch
  have e := scale_identity hp one_pos (show (0:ℝ)<2 by norm_num) (1-h) (1-h) 0
  norm_num at e
  rw [u,v] at e
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,
    halfError,vVal,muVal,qVal] at e ⊢
  linarith

theorem half_improved {I c : ℝ} (hi : 0 < I) (hc : Cut (1/2) I c)
    (hp : 0 < halfBound I) : halfBound I < c := by
  apply (hc.2 _ hp).mp
  refine ⟨hp,scalePoint 1 (1-438/1000) (1-438/1000) 2,?_⟩
  rw [half_loss hi hp (by norm_num) (by norm_num)]
  norm_num [halfBound,axisValue,vVal,muVal,qVal,halfError]
  linarith

theorem half_unit_bound {c : ℝ} (hc : Cut (1/2) 1 c) :
    1291/90112 < (18017/1048576 : ℝ) ∧ 18017/1048576 < c := by
  have h := half_improved one_pos hc (by norm_num [halfBound])
  norm_num [halfBound] at h ⊢
  linarith

theorem physical_witness_half :
    loss ⟨1/2,1,1/100⟩ ⟨1,-1/10,1/40,109/400⟩ - axisValue (1/2) 1 = -4741/30720000 := by
  have hp : Admissible ⟨1/2,1,1/100⟩ := by norm_num [Admissible,RayDomain]
  have hch : closedChamber (weakCode .common) 10 (-1) (1-3/4) := by
    norm_num [closedChamber,closedSide,weakCode]
  have hch' : closedChamber (weakCode .affine) (1/10) (-1) (1-(-69/40)) := by
    norm_num [closedChamber,closedSide,weakCode]
  obtain ⟨u,v⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) (by norm_num : (10:ℝ) ≠ 0) hch
  obtain ⟨u',v'⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) (by norm_num : (1/10:ℝ) ≠ 0) hch'
  have e := scale_identity hp (by norm_num : (0:ℝ)<10) (by norm_num : (0:ℝ)<10)
    (3/4) (-69/40) (axisValue (1/2) 1)
  simp only at e
  rw [u,v,u',v'] at e
  norm_num [scalePoint,chartMap,chartA,chartB,commonA,commonB,affineA,affineB,
    offset,rowVariance,axisValue,vVal,muVal,qVal] at e ⊢
  linarith

theorem half_rational_bounds :
    (0 < (355433/105185280 : ℝ) ∧ 355433/105185280 < halfBound (9/10)) ∧
    (0 < (355433/94666752 : ℝ) ∧ 355433/94666752 < halfBound (10/9)) ∧
    halfBound (1/2) < 0 ∧ halfBound 1 = 18017/1048576 := by
  norm_num [halfBound]

theorem half_sqrt_low {r : ℝ} (hr : 0 < r)
    (e : 54019951165440*r^2 + 116954234880*r - 5050094591 = 0) :
    r < halfBound (Real.sqrt (9/10)) := by
  have hu : r < 87/10000 := by
    by_contra! h
    nlinarith
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9/10)
  have hl : 9486/10000 < Real.sqrt (9/10) := by
    nlinarith [Real.sqrt_nonneg (9/10)]
  have hv : Real.sqrt (9/10) ≤ 1 := by nlinarith
  rw [halfBound,min_eq_right hv]
  linarith

theorem half_sqrt_high {r : ℝ} (hr : r < 1/100)
    (e : 48617956048896*r^2 - 997201870848*r + 5050094591 = 0) :
    0 < r ∧ r < halfBound (Real.sqrt (10/9)) := by
  have hu : r < 92/10000 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr.le)]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10/9)
  have hl : Real.sqrt (10/9) < 10542/10000 := by nlinarith
  have hv : 1 ≤ Real.sqrt (10/9) := by nlinarith [Real.sqrt_nonneg (10/9)]
  rw [halfBound,min_eq_left hv]
  exact ⟨by nlinarith [sq_nonneg r],by linarith⟩

#print axioms halfError
#print axioms halfBound
#print axioms half_loss
#print axioms half_improved
#print axioms half_unit_bound
#print axioms physical_witness_half
#print axioms half_rational_bounds
#print axioms half_sqrt_low
#print axioms half_sqrt_high

end
end MaisO51
