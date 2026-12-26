import MaisO51.RayBounds

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def chamberGap (p : Parameters) (m : ℝ) :=
  ∀ d h k : ℝ, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
    0 < shapeDisc p .common d h (d*k) m ∧
    0 < shapeDisc p .mixed d h (d+(1-d)*k) m

theorem gap_excludes {p : Parameters} {m u : ℝ} (hp : Admissible p)
    (hm : MinimumAt p m) (hu : m ≤ u) (hc : 0 < shapeC p u)
    (ha : 0 < shapeC p m-p.I*(1-p.S)^2/4)
    (aff : ∀ d h, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → 0 < shapeAffine p d h m)
    (gap : chamberGap p u) {z : Config} (hw : Winner p z) (hn : ¬ Axis z)
    (ho : z.w₂^2 ≤ z.w₁^2) : False := by
  obtain ⟨y,⟨hy,he⟩,_⟩ := unique_representative hw hn
  have hy' : y.w₂^2 ≤ y.w₁^2 := by
    rcases he with rfl|rfl <;> simpa [flipWeights] using ho
  obtain ⟨i,r,h,k,T,hr,ht,e,hs,hk,_,_⟩ := ordered_shape hp hy hy'
  have hr' : 0 < r := by linarith
  let d := 1/r
  have hd : 0 < d := one_div_pos.mpr hr'
  have hd' : d ≤ 1 := (div_le_one hr').mpr hr
  have er : 1/d = r := one_div_one_div _
  rw [← er] at hs e
  have hv : loss p (scalePoint (1/d) h k T) ≤ m := by
    rw [e]
    exact ((winner_at_value hm).mp hy.1).le
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have hq := shape_nonpos hp hd ht hs hk hc (hv.trans hu)
  cases i with
  | affine =>
    exact not_lt.mpr (shape_aff_nonpos hp hd ht hs hk ha hv) (aff d h hd hd' hh)
  | common =>
    have ht' : k ∈ Icc (0:ℝ) d := by
      change closedChamber _ d _ _ at hk
      simp [closedChamber,closedSide,weakCode] at hk
      constructor <;> linarith
    have t := (gap d h (k/d) hd hd' hh ⟨div_nonneg ht'.1 hd.le,(div_le_one hd).mpr ht'.2⟩).1
    rw [mul_div_cancel₀ _ hd.ne'] at t
    exact not_lt.mpr hq t
  | mixed =>
    have ht' : k ∈ Icc d 1 := by
      change closedChamber _ d _ _ at hk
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
    exact not_lt.mpr hq t

#print axioms chamberGap
#print axioms gap_excludes

end
end MaisO51
