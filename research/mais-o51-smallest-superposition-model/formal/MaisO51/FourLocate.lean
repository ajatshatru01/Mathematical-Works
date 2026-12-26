import MaisO51.FourBounds

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem four_B_positive {d h k : ℝ} (hd : d ∈ Icc (13/20:ℝ) (37/50))
    (hh : h ≤ 1) (hk : k ≤ 1) : 0 < shapeB fourP .mixed d h k := by
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hr : 1 ≤ 1/d := (one_le_div hp).mpr (by linarith [hd.2])
  have ha : 0 < chartB .common (4/5) (1/d) h := by
    simp only [chartB,commonB,affineB,rowVariance,offset]
    apply add_pos_of_pos_of_nonneg _ (by positivity)
    linarith
  have hb : 0 < chartB .mixed (4/5) d k := by
    have he : chartB .mixed (4/5) d k =
        affineB (1/5) d k + (2*(k-d)^2+(2*k-d)^2)/300 := by
      norm_num [chartB,commonB]
      field_simp
      ring
    rw [he]
    apply add_pos_of_pos_of_nonneg _ (by positivity)
    unfold affineB rowVariance offset
    linarith [hd.1]
  exact add_pos ha (mul_pos (by norm_num : (0:ℝ)<1/5) hb)

theorem four_feasible {d h k : ℝ}
    (hd : d ∈ Icc (13/20:ℝ) (37/50)) (hh : h ∈ Icc (49/50:ℝ) 1)
    (hk : k ∈ Icc (13/20:ℝ) (81/100)) :
    closedChamber (weakCode .common) (1/d) (-1) (1-h) ∧
    closedChamber (weakCode .mixed) d (-1) (1-(d+(1-d)*k)) ∧
    0 < shapeB fourP .mixed d h (d+(1-d)*k) := by
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hr : 1 ≤ 1/d := (one_le_div hp).mpr (by linarith [hd.2])
  have hl : d ≤ d+(1-d)*k := le_add_of_nonneg_right
    (mul_nonneg (by linarith [hd.2]) (by linarith [hk.1]))
  have hu : d+(1-d)*k ≤ 1 := by
    linarith [mul_nonneg (by linarith [hd.2] : 0 ≤ 1-d) (by linarith [hk.2] : 0 ≤ 1-k)]
  refine ⟨?_,?_,four_B_positive hd hh.2 hu⟩
  · simp [closedChamber,closedSide,weakCode,← one_div]
    all_goals repeat' first | constructor | linarith [hh.1,hh.2]
  · simp [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith

theorem four_locate {z : Config} (hz : Representative fourP z) {m : ℝ} (hm : MinimumAt fourP m) :
    ∃ d h k T : ℝ, (d ∈ Icc (13/20:ℝ) (37/50) ∧ h ∈ Icc (49/50:ℝ) 1 ∧
        k ∈ Icc (13/20:ℝ) (81/100)) ∧
      scalePoint (1/d) h (d+(1-d)*k) T = z ∧
      m ∈ Icc (103/10000:ℝ) (10364756/1000000000) ∧
      shapeDisc fourP .mixed d h (d+(1-d)*k) m ≤ 0 ∧
      2*shapeC fourP m*T = shapeB fourP .mixed d h (d+(1-d)*k) := by
  obtain ⟨d,h,b,T,hd,hd',ht,hz',hh,hb,hs,hu⟩ := four_forward_rep hz
  have hw : Winner fourP (scalePoint (1/d) h b T) := by rw [hz']; exact hz.1
  have hi := forward_trial hw
  have hn := shape_negative four_domain.1 hd ht hs hu (by norm_num [shapeC,fourP,qVal]) hi
  let k := (b-d)/(1-d)
  have hk : k ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hd'.le),
      (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hb.2])⟩
  have e : d+(1-d)*k = b := by unfold k; rw [mul_div_cancel₀ _ (sub_pos.mpr hd').ne']; ring
  obtain ⟨box,lo⟩ := fw_local hd hd' hh hk (by rw [e]; exact hn)
  rw [e] at lo
  have hv := (winner_at_value hm).mp hw
  have hl : m ∈ Icc (103/10000:ℝ) (10364756/1000000000) := by
    rw [← hv]
    refine ⟨le_of_not_gt ?_,hi.le⟩
    intro hlt
    exact lt_asymm lo (shape_negative four_domain.1 hd ht hs hu
      (by norm_num [shapeC,fourP,qVal]) hlt)
  have he := shape_square four_domain.1 hd ht hs hu m
  rw [hv,sub_self,mul_zero,mul_zero] at he
  have st := scale_stationary four_domain.1 (one_div_pos.mpr hd) ht h b hw
  obtain ⟨_,v⟩ := chart_values four_domain.1.1.1 four_domain.1.1.2.1 (one_div_pos.mpr hd).ne' hs
  obtain ⟨_,y⟩ := chart_values four_domain.1.1.1 four_domain.1.1.2.1 hd.ne' hu
  rw [one_div_one_div,v,y,hv] at st
  refine ⟨d,h,k,T,box,?_,hl,?_,?_⟩
  · rwa [e]
  · rw [e]; exact le_trans (le_add_of_nonneg_right (by positivity)) he.ge
  · rw [e]
    unfold shapeB shapeC
    linarith [st.1,st.2]

#print axioms four_B_positive
#print axioms four_feasible
#print axioms four_locate

end
end MaisO51
