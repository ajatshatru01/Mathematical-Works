import MaisO51.CoFront
import MaisO51.CoBack

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_ordered {p : Parameters} (hp : Admissible p) {z : Config}
    (hw : Winner p z) (hn : ¬ Axis z) (ho : z.w₂^2 ≤ z.w₁^2) :
    ∃ (i : WeakKind) (d h k T : ℝ), 0 < d ∧ d ≤ 1 ∧ 0 < T ∧
      closedChamber (weakCode .common) (1/d) (-1) (1-h) ∧
      closedChamber (weakCode i) d (-1) (1-k) ∧
      loss p (scalePoint (1/d) h k T) ≤ axisValue p.S p.I := by
  obtain ⟨y,⟨hy,he⟩,_⟩ := unique_representative hw hn
  have hy' : y.w₂^2 ≤ y.w₁^2 := by
    rcases he with rfl|rfl <;> simpa [flipWeights] using ho
  obtain ⟨i,r,h,k,T,hr,ht,e,hs,hu,_,_⟩ := ordered_shape hp hy hy'
  have hr' : 0 < r := by linarith
  refine ⟨i,1/r,h,k,T,one_div_pos.mpr hr',(div_le_one hr').mpr hr,ht,?_,hu,?_⟩
  · rwa [one_div_one_div]
  rw [one_div_one_div,e]
  obtain ⟨a,ha⟩ := axis_family_exists p.S p.I
  exact (hy.1 a).trans (axis_family_value hp a ha).2.le

theorem co_exclude (pos : ∀ d h k : ℝ, d ∈ Icc (0/1:ℝ) (1/1) → h ∈ Icc (0/1:ℝ) (1/1) →
    k ∈ Icc (0/1:ℝ) (1/1) → 0 < coCommon d h k) {z : Config} (hw : Winner coP z) :
    Axis z := by
  by_contra hn
  rcases le_total (z.w₂^2) (z.w₁^2) with ho|ho
  · obtain ⟨i,d,h,k,T,hd,hd',ht,hs,hu,hl⟩ := co_ordered co_domain.1 hw hn ho
    apply coFront_order pos (i:=i) (h:=h) (k:=k) hd hd' ht hs hu
    exact hl.trans (by norm_num [coP,axisValue,vVal,muVal,qVal])
  · have hq : Winner coQ (exchangeFeatures z) := by
      have e : dual coP = coQ := by norm_num [dual,coP,coQ]
      rw [← e]
      exact (reciprocal_winner co_domain.1 _).mp hw
    have hn' : ¬ Axis (exchangeFeatures z) := by simpa [Axis,exchangeFeatures,mul_comm] using hn
    obtain ⟨i,d,h,k,T,hd,hd',ht,hs,hu,hl⟩ := co_ordered co_domain.2 hq hn' ho
    apply coBack_order (i:=i) (h:=h) (k:=k) hd hd' ht hs hu
    exact hl.trans (by norm_num [coQ,axisValue,vVal,muVal,qVal])

#print axioms co_ordered
#print axioms co_exclude

end
end MaisO51
