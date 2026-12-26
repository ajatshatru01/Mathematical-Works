import MaisO51.ThirdBounds
import MaisO51.AsymmetricCases

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem third_strong {z : Config} (hz : z ∈ strongReps thirdP) :
    ∃ d h k T, 0 < d ∧ d < 1 ∧ 0 < T ∧ scalePoint (1/d) h k T = z ∧
      h ∈ Icc (0:ℝ) 1 ∧ k ∈ Icc (0:ℝ) d ∧
      closedChamber (weakCode .common) (1/d) (-1) (1-h) ∧
      closedChamber (weakCode .common) d (-1) (1-k) := by
  have h := hz.2
  have ho : z.w₂^2 < z.w₁^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  obtain ⟨i,r,x,k,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape third_domain hz.1 ho.le
  have hlt : 1 < r := hr.lt_of_ne (by
    intro he
    rw [← he] at ha hb
    rw [ha,hb,div_one] at ho
    exact lt_irrefl _ ho)
  have hd : 0 < r := by linarith
  have hn := third_order (h:=x) (k:=k) (i:=i) (one_div_pos.mpr hd) ((div_lt_one hd).mpr hlt) ht
  rw [one_div_one_div,hz'] at hn
  obtain ⟨rfl,hk,hx⟩ := hn hs hu hz.1.1
  refine ⟨1/r,x,k,T,one_div_pos.mpr hd,(div_lt_one hd).mpr hlt,ht,?_,hx,hk,?_,hu⟩
  · rwa [one_div_one_div]
  · rwa [one_div_one_div]

theorem third_locate (cover : ∀ d h k : ℝ, d ∈ Icc (0:ℝ) 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
      0 < thirdCommon d h k ∨ thirdBox d h k)
    {z : Config} (hz : z ∈ strongReps thirdP) {m : ℝ} (hm : MinimumAt thirdP m) :
    ∃ d h k T : ℝ, thirdBox d h k ∧
      scalePoint (1/d) h (d*k) T = z ∧
      m ∈ Icc (10949/100000:ℝ) (10949195/100000000) ∧
      shapeDisc thirdP .common d h (d*k) m ≤ 0 ∧
      2*shapeC thirdP m*T = shapeB thirdP .common d h (d*k) := by
  obtain ⟨d,h,b,T,hd,hd',ht,hz',hh,hb,hs,hu⟩ := third_strong hz
  have hw : Winner thirdP (scalePoint (1/d) h b T) := by rw [hz']; exact hz.1.1
  have hi := third_trial hw
  have hn := shape_negative third_domain hd ht hs hu (by norm_num [shapeC,thirdP,qVal]) hi
  let k := b/d
  have hk : k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hb.1 hd.le,(div_le_one hd).mpr hb.2⟩
  have e : d*k = b := mul_div_cancel₀ _ hd.ne'
  have box := (cover d h k ⟨hd.le,hd'.le⟩ hh hk).resolve_left (by
    rw [thirdCommon_eq hd,e]; exact not_lt.mpr hn.le)
  have lo := thirdLowPos1 (d:=d) (h:=h) (k:=k)
    (by simpa only [show (229/500:ℝ) = 458/1000 by norm_num,show (231/500:ℝ) = 462/1000 by norm_num] using box.1)
    (by simpa only [show (83/125:ℝ) = 664/1000 by norm_num] using box.2.1) box.2.2
  rw [thirdLow_eq hd,e] at lo
  have hv := (winner_at_value hm).mp hw
  have hl : m ∈ Icc (10949/100000:ℝ) (10949195/100000000) := by
    rw [← hv]
    refine ⟨le_of_not_gt ?_,hi.le⟩
    intro hlt
    exact lt_asymm lo (shape_negative third_domain hd ht hs hu
      (by norm_num [shapeC,thirdP,qVal]) hlt)
  have he := shape_square third_domain hd ht hs hu m
  rw [hv,sub_self,mul_zero,mul_zero] at he
  have st := scale_stationary third_domain (one_div_pos.mpr hd) ht h b hw
  obtain ⟨_,v⟩ := chart_values third_domain.1.1 third_domain.1.2.1 (one_div_pos.mpr hd).ne' hs
  obtain ⟨_,y⟩ := chart_values third_domain.1.1 third_domain.1.2.1 hd.ne' hu
  rw [one_div_one_div,v,y,hv] at st
  refine ⟨d,h,k,T,box,?_,hl,?_,?_⟩
  · rwa [e]
  · rw [e]; exact le_trans (le_add_of_nonneg_right (by positivity)) he.ge
  · rw [e]
    unfold shapeB shapeC
    linarith [st.1,st.2]

#print axioms third_strong
#print axioms third_locate

end
end MaisO51
