import MaisO51.RaySideBase

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem ray_locate {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (side : raySides l m) {z : Config} (hz : Representative (coAt l) z) :
    ∃ d h k T, 0 < d ∧ d < 1 ∧ h ∈ Icc (0:ℝ) 1 ∧ k ∈ Icc (0:ℝ) 1 ∧
      scalePoint (1/d) h (d*k) T = z ∧ rayF (rayC m) d h k + 8*rayC m*l ≤ 0 ∧
      2*shapeC (coAt l) m*T = shapeB (coAt l) .common d h (d*k) := by
  have hc := (rayC_bounds hp hm).1
  unfold rayC at hc
  have hl : 0 < l := hp.2
  have ho : z.w₂^2 < z.w₁^2 := by
    apply lt_of_not_ge
    intro h
    have hq : Admissible (dual (coAt l)) := by
      norm_num [Admissible,RayDomain,dual,coAt]
      positivity
    have hm' : MinimumAt (dual (coAt l)) (m/(9/10)) := (reciprocal_minimum hp).mp hm
    have hw := (reciprocal_winner hp _).mp hz.1
    have hn : ¬ Axis (exchangeFeatures z) := by simpa [Axis,exchangeFeatures,mul_comm] using hz.2.1
    exact gap_excludes hq hm' le_rfl
      (by norm_num [shapeC,dual,coAt,qVal]; linarith)
      (by norm_num [shapeC,dual,coAt,qVal]; linarith)
      (fun _ _ a b e => raR_positive a b e hp hm) side.1 hw hn h
  obtain ⟨i,r,h,b,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape hp hz ho.le
  have hlt : 1 < r := hr.lt_of_ne (by
    intro he
    rw [← he] at ha hb
    rw [ha,hb,div_one] at ho
    exact lt_irrefl _ ho)
  have hr' : 0 < r := by linarith
  let d := 1/r
  have hd : 0 < d := one_div_pos.mpr hr'
  have hd' : d < 1 := (div_lt_one hr').mpr hlt
  have er : 1/d = r := one_div_one_div _
  rw [← er] at hs hz'
  have hw : Winner (coAt l) (scalePoint (1/d) h b T) := by rw [hz']; exact hz.1
  have hv := (winner_at_value hm).mp hw
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have hn := shape_nonpos hp hd ht hs hu (by norm_num [shapeC,coAt,qVal]; linarith) hv.le
  change closedChamber _ d _ _ at hu
  cases i with
  | affine =>
    have he := shape_aff_nonpos hp hd ht hs hu (by norm_num [shapeC,coAt,qVal]; linarith) hv.le
    exact (not_lt.mpr he (raF_positive hd hd'.le hh hp hm)).elim
  | mixed =>
    have hb' : b ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have hx : (b-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hb'.1) (sub_nonneg.mpr hd'.le),
        (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hb'.2])⟩
    have e := side.2 _ _ _ hd hd'.le hh hx
    rw [mul_div_cancel₀ _ (sub_pos.mpr hd').ne',show d+(b-d) = b by ring] at e
    exact (not_lt.mpr hn e).elim
  | common =>
    have hb' : b ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have st := scale_stationary hp (one_div_pos.mpr hd) ht h b hw
    obtain ⟨_,v⟩ := chart_values hp.1.1 hp.1.2.1 (one_div_pos.mpr hd).ne' hs
    obtain ⟨_,y⟩ := chart_values hp.1.1 hp.1.2.1 hd.ne' hu
    rw [v,one_div_one_div d,y,hv] at st
    refine ⟨d,h,b/d,T,hd,hd',hh,⟨div_nonneg hb'.1 hd.le,(div_le_one hd).mpr hb'.2⟩,?_,?_,?_⟩
    · rwa [mul_div_cancel₀ _ hd.ne']
    · apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos hd)
      rw [← ray_disc_eq,mul_div_cancel₀ _ hd.ne']
      exact hn
    · rw [mul_div_cancel₀ _ hd.ne']
      unfold shapeB shapeC
      linarith [st.1,st.2]

#print axioms ray_locate

end
end MaisO51
