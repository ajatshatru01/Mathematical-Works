import MaisO51.ThirdLocate
import MaisO51.ThirdConvex

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem third_feasible {d h k : ℝ}
    (hd : d ∈ Icc (458/1000:ℝ) (462/1000)) (hh : h ∈ Icc (659/1000:ℝ) (664/1000))
    (hk : k ∈ Icc (41/1000:ℝ) (51/1000)) :
    closedChamber (weakCode .common) (1/d) (-1) (1-h) ∧
    closedChamber (weakCode .common) d (-1) (1-d*k) ∧
    0 < shapeB thirdP .common d h (d*k) := by
  have hp : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have hr : 2 ≤ 1/d := (le_div_iff₀ hp).mpr (by linarith [hd.2])
  have hl := mul_nonneg hp.le (show 0 ≤ k by linarith [hk.1])
  have hu : d*k ≤ d := mul_le_of_le_one_right hp.le (by linarith [hk.2])
  refine ⟨?_,?_,?_⟩
  · simp [closedChamber,closedSide,weakCode,← one_div]
    all_goals repeat' first | constructor | linarith [hh.1,hh.2]
  · simp [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith [hd.2]
  · have aux (x y : ℝ) (hx : 0 < x) (hy : y ≤ 2/3) : 0 < chartB .common (1/3) x y := by
      simp only [chartB,commonB,affineB,rowVariance,offset]
      apply add_pos_of_pos_of_nonneg _ (by positivity)
      linarith
    exact add_pos (aux _ _ (one_div_pos.mpr hp) (by linarith [hh.2] : h ≤ 2/3))
      (mul_pos one_pos (aux _ _ hp (by linarith [hd.2] : d*k ≤ 2/3)))

theorem third_nonnegative {m : ℝ} (hm : MinimumAt thirdP m)
    (hm' : m ∈ Icc (10949/100000:ℝ) (10949195/100000000))
    (d h k : ℝ) (hb : thirdBox d h k) : 0 ≤ thirdValue d h k m := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hb.1.1
  have hc : 0 < shapeC thirdP m := by norm_num [shapeC,thirdP,qVal]; linarith [hm'.2]
  obtain ⟨hs,hu,hp⟩ := third_feasible hb.1 hb.2.1 hb.2.2
  let T := shapeB thirdP .common d h (d*k)/(2*shapeC thirdP m)
  have ht : 0 < T := div_pos hp (by positivity)
  have e := shape_square third_domain hd ht hs hu m
  have e1 : 2*shapeC thirdP m*T = shapeB thirdP .common d h (d*k) :=
    mul_div_cancel₀ _ (by positivity)
  rw [e1,sub_self,third_eq hd] at e
  obtain ⟨z,hz,hv⟩ := hm
  have hl := sub_nonneg.mpr (hv.symm.le.trans (hz (scalePoint (1/d) h (d*k) T)))
  have hg := mul_nonneg (by positivity : 0 ≤ 4*shapeC thirdP m*d^2) (mul_nonneg (sq_nonneg T) hl)
  rw [e] at hg
  simpa using hg

theorem third_unique_rep (cover : ∀ d h k : ℝ, d ∈ Icc (0:ℝ) 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
    0 < thirdCommon d h k ∨ thirdBox d h k) : (strongReps thirdP).Subsingleton := by
  intro x hx y hy
  let m := loss thirdP x
  have hm : MinimumAt thirdP m := ⟨x,hx.1.1,rfl⟩
  obtain ⟨d,h,k,T,box,hx',hm',hn,hT⟩ := third_locate cover hx hm
  obtain ⟨a,b,c,U,box',hy',_,hn',hU⟩ := third_locate cover hy hm
  rw [third_eq (by linarith [box.1.1] : 0 < d)] at hn
  rw [third_eq (by linarith [box'.1.1] : 0 < a)] at hn'
  obtain ⟨rfl,rfl,rfl⟩ := thirdUnique box box' hm' (third_nonnegative hm hm') hn hn'
  have hc : 0 < shapeC thirdP m := by norm_num [shapeC,thirdP,qVal]; linarith [hm'.2]
  have e : T = U := mul_left_cancel₀ (by positivity : 2*shapeC thirdP m ≠ 0) (hT.trans hU.symm)
  subst U
  exact hx'.symm.trans hy'


theorem third_count_of_cover (cover : ∀ d h k : ℝ, d ∈ Icc (0:ℝ) 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
    0 < thirdCommon d h k ∨ thirdBox d h k) : (winners thirdP).ncard = 4 ∧ (strongReps thirdP).ncard = 1 := by
  have hp := third_domain
  have hf : (strongReps thirdP).Finite := (winning_finiteness hp).1.subset fun _ hz => hz.1
  have hn := (ncard_le_one_iff hf).mpr (fun hx hy => third_unique_rep cover hx hy)
  have hs : symmetricReps thirdP = ∅ := Set.eq_empty_iff_forall_not_mem.mpr
    fun z hz => (third_asymmetric.1 z hz.1.1).2 hz.2
  have ha : ¬ MinimumAt thirdP (axisValue thirdP.S 1) := by
    rintro ⟨z,hz,hv⟩
    have hh := third_trial hz
    rw [hv] at hh
    norm_num [thirdP,axisValue,vVal,qVal,muVal] at hh
  have he := equal_count hp rfl
  rw [hs,ncard_empty,if_neg ha] at he
  have hl : 4 ≤ (winners thirdP).ncard := third_four.1
  omega

#print axioms third_feasible
#print axioms third_nonnegative
#print axioms third_unique_rep
#print axioms third_count_of_cover

end
end MaisO51
