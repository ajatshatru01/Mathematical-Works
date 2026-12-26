import MaisO51.LowExclude
import MaisO51.LowLower

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem low_cut {f : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (he : lowRootPoly f = 0) :
    Cut (3/10) (99999/100000) (lowPenalty f) := by
  have hl := (low_bounds hf he).2.1
  have hp : Admissible (lowAt (lowPenalty f)) :=
    ⟨by norm_num [lowAt,RayDomain],show 0 < lowPenalty f by linarith⟩
  refine ⟨hp.2.le,?_⟩
  intro l h
  constructor
  · rintro ⟨_,z,hz⟩
    apply lt_of_not_ge
    intro hn
    obtain ⟨y,hy⟩ := winner_exists hp
    have ha := axis_lower hp y (low_axes hf he hy)
    exact not_lt.mpr (ha.trans ((hy z).trans
      (co_penalty_le (p:=lowAt (lowPenalty f)) (q:=lowAt l) rfl rfl hn z))) hz
  · intro ht
    obtain ⟨z,hz⟩ := low_improve hf he h ht
    exact ⟨h,z,hz.trans_eq low_axis_value.symm⟩

theorem low_tail {f l : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (he : lowRootPoly f = 0)
    (ht : lowPenalty f ≤ l) :
    (∀ z, Winner (lowAt l) z ↔ axisFamily (3/10) (99999/100000) z) ∧
    (winners (lowAt l)).ncard = 2 ∧
    (winners (dual (lowAt l))).ncard = 2 ∧
    (∀ z, Winner (dual (lowAt l)) z ↔ axisFamily (3/10) (99999/100000) (exchangeFeatures z)) := by
  have hl := (low_bounds hf he).2.1
  have hp : Admissible (lowAt l) := ⟨by norm_num [lowAt,RayDomain],show 0 < l by linarith⟩
  have hc := low_cut hf he
  have hm : MinimumAt (lowAt l) (axisValue (3/10) (99999/100000)) := cut_minimum hp.1 hc hp.2 ht
  have hax (z : Config) (hz : Winner (lowAt l) z) : Axis z := by
    rcases ht.eq_or_lt with rfl|hu
    · exact low_axes hf he hz
    · exact (axis_family_value hp z ((cut_above hp.1 hc hp.2 hu z).mp hz)).1
  have hw (z : Config) : Winner (lowAt l) z ↔ axisFamily (3/10) (99999/100000) z := by
    change _ ↔ axisFamily (lowAt l).S (lowAt l).I z
    rw [axis_family_exact hp]
    exact ⟨fun hz => ⟨hax z hz,(winner_at_value hm).mp hz⟩,fun h => (winner_at_value hm).mpr h.2⟩
  have hr : representatives (lowAt l) = ∅ :=
    Set.eq_empty_iff_forall_not_mem.mpr fun z hz => hz.2.1 (hax z hz.1)
  have hn : (winners (lowAt l)).ncard = 2 := by
    rw [winner_count hp (winning_finiteness hp).1,hr,AxisCount]
    change MinimumAt (lowAt l) (axisValue (lowAt l).S (lowAt l).I) at hm
    rw [if_pos hm]
    norm_num [lowAt]
  refine ⟨hw,hn,(reciprocal_count hp).symm.trans hn,?_⟩
  intro z
  rw [← hw,reciprocal_winner hp,exchange_twice]

#print axioms low_cut
#print axioms low_tail

end
end MaisO51
