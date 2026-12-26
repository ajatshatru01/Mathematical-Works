import MaisO51.LowAffine

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem low_chambers {p q : Parameters} {m : ℝ} (_hp : Admissible p) (hq' : Admissible q)
    (es : q.S = p.S) (ei : q.I = p.I) (el : q.lam ≤ p.lam)
    (hc : 0 < shapeC q m) (gap : chamberGap q m) {d h k T : ℝ} {i : WeakKind}
    (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hk : closedChamber (weakCode i) d (-1) (1-k))
    (hv : loss p (scalePoint (1/d) h k T) ≤ m) :
    i = .affine ∧ h ∈ Icc (0:ℝ) 1 ∧ loss q (scalePoint (1/d) h k T) ≤ m := by
  have hw := (co_penalty_le es ei el _).trans hv
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have hq := shape_nonpos hq' hd ht hs hk hc hw
  cases i with
  | affine => exact ⟨rfl,hh,hw⟩
  | common =>
    have ht' : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hk
      constructor <;> linarith
    have t := (gap d h (k/d) hd hd' hh ⟨div_nonneg ht'.1 hd.le,(div_le_one hd).mpr ht'.2⟩).1
    rw [mul_div_cancel₀ _ hd.ne'] at t
    exact (not_lt.mpr hq t).elim
  | mixed =>
    have ht' : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hk
      constructor <;> linarith
    obtain ⟨x,hx,ex⟩ : ∃ x ∈ Icc (0:ℝ) 1, d+(1-d)*x = k := by
      rcases hd'.eq_or_lt with h1|h1
      · exact ⟨0,by norm_num,by linarith [ht'.1,ht'.2]⟩
      have e1 := sub_pos.mpr h1
      refine ⟨(k-d)/(1-d),⟨div_nonneg (sub_nonneg.mpr ht'.1) e1.le,
        (div_le_one e1).mpr (by linarith [ht'.2])⟩,?_⟩
      rw [mul_div_cancel₀ _ e1.ne']
      ring
    have t := (gap d h x hd hd' hh hx).2
    rw [ex] at t
    exact (not_lt.mpr hq t).elim

theorem low_axes {f : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (he : lowRootPoly f = 0)
    {z : Config} (hw : Winner (lowAt (lowPenalty f)) z) : Axis z := by
  have hl := (low_bounds hf he).2.1
  have hp : Admissible (lowAt (lowPenalty f)) :=
    ⟨by norm_num [lowAt,RayDomain],show 0 < lowPenalty f by linarith⟩
  by_contra hn
  rcases le_total (z.w₂^2) (z.w₁^2) with ho|ho
  · obtain ⟨i,d,h,k,T,hd,hd',ht,hs,hk,hv⟩ := co_ordered hp hw hn ho
    change _ ≤ axisValue (3/10) (99999/100000) at hv
    rw [low_axis_value] at hv
    obtain ⟨rfl,hh,_⟩ := low_chambers hp
      (show Admissible (lowAt (63/5000)) by norm_num [lowAt,Admissible,RayDomain])
      rfl rfl hl.le (by norm_num [shapeC,lowAt,lowAxis,qVal]) lcF_gap hd hd' ht hs hk hv
    exact not_lt.mpr (shape_aff_nonpos hp hd ht hs hk
      (by norm_num [shapeC,lowAt,lowAxis,qVal]) hv) (low_aff_pos hf he hd hd' hh)
  · have hq : Admissible (dual (lowAt (lowPenalty f))) := by
      norm_num [Admissible,RayDomain,dual,lowAt]
      have hpos : 0 < lowPenalty f := by linarith
      positivity
    have hx := (reciprocal_winner hp _).mp hw
    have hn' : ¬ Axis (exchangeFeatures z) := by simpa [Axis,exchangeFeatures,mul_comm] using hn
    obtain ⟨i,d,h,k,T,hd,hd',ht,hs,hk,hv⟩ := co_ordered hq hx hn' ho
    have hv' := hv.trans (show axisValue (dual (lowAt (lowPenalty f))).S
      (dual (lowAt (lowPenalty f))).I ≤ lowAxis/(99999/100000) by
      norm_num [axisValue,dual,lowAt,lowAxis,vVal,qVal,muVal])
    have hq' : Admissible (dual (lowAt (63/5000))) := by
      norm_num [Admissible,RayDomain,dual,lowAt]
    obtain ⟨rfl,hh,hl'⟩ := low_chambers hq hq' rfl rfl
      (div_le_div_of_nonneg_right hl.le (by norm_num : (0:ℝ) ≤ 99999/100000))
      (by norm_num [shapeC,dual,lowAt,lowAxis,qVal]) lcR_gap hd hd' ht hs hk hv'
    have en := shape_aff_nonpos hq' hd ht hs hk
      (by norm_num [shapeC,dual,lowAt,lowAxis,qVal]) hl'
    rw [lcRA_eq hd h 0] at en
    exact not_lt.mpr en (lcRAPos1 (by norm_num; exact ⟨hd.le,hd'⟩)
      (by simpa using hh) (by norm_num))

#print axioms low_chambers
#print axioms low_axes

end
end MaisO51
