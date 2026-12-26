import MaisO51.FifthBounds
import MaisO51.FifthConvex

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem fifth_nonnegative {m : ℝ} (hm : MinimumAt fifthParams m)
    (hm' : m ∈ Icc (106/1000:ℝ) (106592617/1000000000))
    (d h : ℝ) (hb : fifthRect d h) : 0 ≤ fifthF d h m := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hb.1.1
  have he : 4 ≤ 1/d := (le_div_iff₀ hd).mpr (by linarith [hb.1.2])
  have hr : 0 < fifthR m := by unfold fifthR; linarith [hm'.2]
  let T := fifthB0 d h/(2*fifthR m)
  have ht : 5/2 < T := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*fifthR m)).mpr
    have e : 0 ≤ (1-1/5)^2*h^4/(12*(1/d)^2) := by positivity
    simp only [fifthB0,fifthR,chartB,commonB,affineB,rowVariance,offset]
    linarith [hm'.1,hb.2.2]
  let k := 1-(4/5)*(1-d)/2-2*T/5
  have hk : k < 0 := by unfold k; linarith [hb.1.2]
  have hs : closedChamber (weakCode .common) (1/d) (-1) (1-h) := by
    simp [closedChamber,closedSide,weakCode,← one_div]
    all_goals repeat' first | constructor | linarith [hb.2.1,hb.2.2]
  have hu : closedChamber (weakCode .affine) d (-1) (1-k) := by
    simp [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith
  have e := fifth_identity hd (lt_trans (by norm_num) ht) hs hu m
  have e1 : 2*fifthR m*T = fifthB0 d h := mul_div_cancel₀ _ (by positivity)
  have e2 : offset (4/5) d k + 2*T/5 = 0 := by unfold offset k; ring
  rw [e1,sub_self,e2] at e
  obtain ⟨z,hz,hv⟩ := hm
  have hl := sub_nonneg.mpr (hv.symm.le.trans (hz (scalePoint (1/d) h k T)))
  have hg := mul_nonneg (by positivity : 0 ≤ 4*fifthR m*d^2) (mul_nonneg (sq_nonneg T) hl)
  rw [e] at hg
  simpa using hg

theorem fifth_locate {z : Config} (hz : z ∈ strongReps fifthParams) {m : ℝ}
    (hm : MinimumAt fifthParams m) :
    ∃ d h k T : ℝ, fifthRect d h ∧ scalePoint (1/d) h k T = z ∧
      m ∈ Icc (106/1000:ℝ) (106592617/1000000000) ∧ fifthF d h m ≤ 0 ∧
      2*fifthR m*T = fifthB0 d h ∧ offset (4/5) d k + 2*T/5 = 0 := by
  have ho : z.w₂^2 < z.w₁^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ hz.2 (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  obtain ⟨i,r,h,k,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape fifth_domain hz.1 ho.le
  have hlt : 1 < r := hr.lt_of_ne (by
    intro e
    rw [← e] at ha hb
    rw [ha,hb,div_one] at ho
    exact lt_irrefl _ ho)
  let d := 1/r
  have hd : 0 < d := one_div_pos.mpr (by linarith)
  have hd' : d < 1 := (div_lt_one (by linarith : 0 < r)).mpr hlt
  have e : 1/d = r := one_div_one_div r
  rw [← e] at hs hz'
  have hw : Winner fifthParams (scalePoint (1/d) h k T) := by rw [hz']; exact hz.1.1
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have hg := fifth_negative hd ht hs hu hw
  cases i with
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      change closedChamber (weakCode .mixed) d (-1) (1-k) at hu
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    exact (lt_asymm hg (mixed_fifth_pos hd hd' hh hk)).elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      change closedChamber (weakCode .common) d (-1) (1-k) at hu
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    exact (lt_asymm hg (common_fifth_pos hd hd'.le hh hk)).elim
  | affine =>
    have ht' := fifth_trial hw
    have hv := (winner_at_value hm).mp hw
    obtain ⟨box,lo⟩ := affine_fifth_box hd hd'.le hh
      (fifth_affine_negative hd ht hs hu (by norm_num [fifthR]) ht')
    have hm' : m ∈ Icc (106/1000:ℝ) (106592617/1000000000) := by
      rw [← hv]
      refine ⟨le_of_not_gt ?_,ht'.le⟩
      intro hl
      exact lt_asymm lo (fifth_affine_negative hd ht hs hu (by norm_num [fifthR]) hl)
    have hn := fifth_nonnegative hm hm' d h box
    have hr' : 0 < fifthR m := by unfold fifthR; linarith [hm'.2]
    have he := fifth_identity hd ht hs hu m
    rw [hv,sub_self,mul_zero,mul_zero] at he
    have hp := mul_nonneg (sq_nonneg d) (sq_nonneg (2*fifthR m*T-fifthB0 d h))
    have hq := mul_nonneg (by positivity : 0 ≤ 4*fifthR m*d^2)
      (sq_nonneg (offset (4/5) d k + 2*T/5))
    refine ⟨d,h,k,T,box,hz',hm',by linarith only [he,hp,hq],?_,?_⟩
    · by_contra hne
      have hu' := mul_pos (sq_pos_of_pos hd) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith only [he,hn,hu',hq]
    · by_contra hne
      have hu' := mul_pos (by positivity : 0 < 4*fifthR m*d^2) (sq_pos_of_ne_zero hne)
      linarith only [he,hn,hp,hu']

theorem fifth_unique_strong : (strongReps fifthParams).Subsingleton := by
  intro x hx y hy
  let m := loss fifthParams x
  have hm : MinimumAt fifthParams m := ⟨x,hx.1.1,rfl⟩
  obtain ⟨d,h,k,T,box,hx',hm',hn,hT,hk⟩ := fifth_locate hx hm
  obtain ⟨a,b,c,U,box',hy',_,hn',hU,hc⟩ := fifth_locate hy hm
  obtain ⟨rfl,rfl⟩ := fifthUnique box box' hm' (fifth_nonnegative hm hm') hn hn'
  have hr : 0 < fifthR m := by unfold fifthR; linarith [hm'.2]
  have e : T = U := mul_left_cancel₀ (by positivity : 2*fifthR m ≠ 0) (hT.trans hU.symm)
  subst U
  have eq : k = c := by unfold offset at hk hc; linarith only [hk,hc]
  subst c
  exact hx'.symm.trans hy'

theorem fifth_count : (winners fifthParams).ncard = 4 ∧ (strongReps fifthParams).ncard = 1 := by
  have hp := fifth_domain
  have hf : (strongReps fifthParams).Finite := (winning_finiteness hp).1.subset fun _ hz => hz.1
  have hn := (ncard_le_one_iff hf).mpr (fun hx hy => fifth_unique_strong hx hy)
  have hs : symmetricReps fifthParams = ∅ := Set.eq_empty_iff_forall_not_mem.mpr
    fun z hz => (fifth_asymmetric.1 z hz.1.1).2 hz.2
  have ha : ¬ MinimumAt fifthParams (axisValue fifthParams.S 1) := by
    rintro ⟨z,hz,hv⟩
    have hh := fifth_trial hz
    rw [hv] at hh
    norm_num [fifthParams,axisValue,vVal,qVal,muVal] at hh
  have he := equal_count hp rfl
  rw [hs,ncard_empty,if_neg ha] at he
  have hl : 4 ≤ (winners fifthParams).ncard := fifth_four.1
  omega

#print axioms fifth_nonnegative
#print axioms fifth_locate
#print axioms fifth_unique_strong
#print axioms fifth_count

end
end MaisO51
