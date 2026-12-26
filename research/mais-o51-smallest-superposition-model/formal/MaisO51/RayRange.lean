import MaisO51.RayCeiling
import MaisO51.RayAffine

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem ray_range {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) :
    287/6000 < m ∧ rayC m ∈ Ico (127/750:ℝ) (411/2000) := by
  have hc := (rayC_bounds hp hm).1
  have hl : 0 < l := hp.2
  have ht : 287/6000 < m := by
    apply lt_of_not_ge
    intro hx
    obtain ⟨z,hz⟩ := winner_exists hp
    have hv := (winner_at_value hm).mp hz
    have hn : ¬ Axis z := by
      intro ha
      have hb := axis_lower hp z ha
      rw [hv] at hb
      norm_num [coAt,axisValue,vVal,muVal,qVal] at hb
      linarith
    unfold rayC at hc
    rcases le_total (z.w₂^2) (z.w₁^2) with ho|ho
    · exact gap_excludes hp hm hx (by norm_num [shapeC,coAt,qVal])
        (by norm_num [shapeC,coAt,qVal]; linarith)
        (fun _ _ a b e => raF_positive a b e hp hm) (rayF_gap hl) hz hn ho
    · have hq : Admissible (dual (coAt l)) := by
        norm_num [Admissible,RayDomain,dual,coAt]
        positivity
      have hm' : MinimumAt (dual (coAt l)) (m/(9/10)) := (reciprocal_minimum hp).mp hm
      have hw := (reciprocal_winner hp _).mp hz
      have hn' : ¬ Axis (exchangeFeatures z) := by simpa [Axis,exchangeFeatures,mul_comm] using hn
      exact gap_excludes hq hm' (u:=(287/6000)/(9/10)) (by linarith)
        (by norm_num [shapeC,dual,coAt,qVal])
        (by norm_num [shapeC,dual,coAt,qVal]; linarith)
        (fun _ _ a b e => raR_positive a b e hp hm) (rayR_gap hl) hw hn' ho
  exact ⟨ht,hc,by unfold rayC; linarith⟩

#print axioms ray_range

end
end MaisO51
