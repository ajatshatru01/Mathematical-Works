import MaisO51.LoOrder
import MaisO51.CoFeasible
import MaisO51.CoExclude

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_penalty_le {p q : Parameters} (hs : p.S = q.S) (hi : p.I = q.I)
    (hl : p.lam ≤ q.lam) (z : Config) : loss p z ≤ loss q z := by
  rw [loss_penalty p,loss_penalty q,hs,hi]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem co_locate {c : ℝ} (hc : coLo < c) (had : Admissible (coAt c))
    (hm : MinimumAt (coAt c) (21/250)) {z : Config} (hz : Representative (coAt c) z) :
    ∃ d h k T, coBox d h k ∧ scalePoint (1/d) h (d*k) T = z ∧
      coDisc c d h k ≤ 0 ∧
      2*shapeC (coAt c) (21/250)*T = shapeB (coAt c) .common d h (d*k) := by
  have ho : z.w₂^2 ≤ z.w₁^2 := by
    apply le_of_not_gt
    intro hn
    have hq := (reciprocal_winner had _).mp hz.1
    have hn' : ¬ Axis (exchangeFeatures z) := by
      simpa [Axis,exchangeFeatures,mul_comm] using hz.2.1
    have hq' : Admissible (dual (coAt c)) := by
      have ht : 0 < c := had.2
      norm_num [Admissible,RayDomain,dual,coAt]
      positivity
    obtain ⟨i,d,h,k,T,hd,hd',ht,hs,hu,hl⟩ := co_ordered hq' hq hn' hn.le
    apply loBack_order (i:=i) (h:=h) (k:=k) hd hd' ht hs hu
    have e : loQ.I = (dual (coAt c)).I := by norm_num [loQ,dual,coAt]
    have el : loQ.lam ≤ (dual (coAt c)).lam := div_le_div_of_nonneg_right hc.le (by norm_num)
    refine (co_penalty_le (p:=loQ) (q:=dual (coAt c)) rfl e el _).trans (hl.trans ?_)
    norm_num [axisValue,dual,coAt,vVal,qVal,muVal]
  obtain ⟨i,r,h,b,T,hr,ht,hz',hs,hu,_,_⟩ := ordered_shape had hz ho
  have hr' : 0 < r := by linarith
  let d := 1/r
  have hd : 0 < d := one_div_pos.mpr hr'
  have hd' : d ≤ 1 := (div_le_one hr').mpr hr
  have er : 1/d = r := one_div_one_div _
  rw [← er] at hs hz'
  have hw : Winner (coAt c) (scalePoint (1/d) h b T) := by rw [hz']; exact hz.1
  have hv := (winner_at_value hm).mp hw
  have el : loss loP (scalePoint (1/d) h b T) ≤ 21/250 :=
    (co_penalty_le (p:=loP) (q:=coAt c) rfl rfl hc.le _).trans hv.le
  obtain ⟨rfl,hb⟩ := loFront_order (i:=i) (h:=h) (k:=b) hd hd' ht hs hu el
  have he := shape_square had hd ht hs hu (21/250)
  rw [hv,sub_self,mul_zero,mul_zero] at he
  have hn : coDisc c d h (b/d) ≤ 0 := by
    rw [← co_delta_eq hd,mul_div_cancel₀ _ hd.ne']
    exact le_trans (le_add_of_nonneg_right (by positivity)) he.ge
  have st := scale_stationary had (one_div_pos.mpr hd) ht h b hw
  obtain ⟨_,v⟩ := chart_values had.1.1 had.1.2.1 (one_div_pos.mpr hd).ne' hs
  obtain ⟨_,y⟩ := chart_values had.1.1 had.1.2.1 hd.ne' hu
  rw [v,one_div_one_div d,y,hv] at st
  refine ⟨d,h,b/d,T,hb,?_,hn,?_⟩
  · rwa [mul_div_cancel₀ _ hd.ne']
  · rw [mul_div_cancel₀ _ hd.ne']
    unfold shapeB shapeC
    linarith [st.1,st.2]

#print axioms co_penalty_le
#print axioms co_locate

end
end MaisO51
