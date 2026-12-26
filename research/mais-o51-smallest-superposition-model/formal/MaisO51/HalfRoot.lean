import MaisO51.HalfTrials

namespace MaisO51
noncomputable section
open Set

def halfU (h : ℝ) := -25*h^4+200*h^3+750*h^2+400*h+137
def halfV (h : ℝ) := 25*h^4-100*h^3+150*h^2+500*h+275
def halfP (h : ℝ) := 25*h^7-300*h^6-525*h^5+1750*h^4+201*h^3+672*h^2+1303*h-270

theorem half_increasing : StrictMonoOn halfP (Icc (0:ℝ) 1) := by
  have hc : Continuous halfP := by unfold halfP; fun_prop
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hd : HasDerivAt halfP
      (175*x^6-1800*x^5-2625*x^4+7000*x^3+603*x^2+1344*x+1303) x := by
    unfold halfP
    convert (((((((((hasDerivAt_id' x).pow 7).const_mul 25).sub
      (((hasDerivAt_id' x).pow 6).const_mul 300)).sub
      (((hasDerivAt_id' x).pow 5).const_mul 525)).add
      (((hasDerivAt_id' x).pow 4).const_mul 1750)).add
      (((hasDerivAt_id' x).pow 3).const_mul 201)).add
      (((hasDerivAt_id' x).pow 2).const_mul 672)).add
      ((hasDerivAt_id' x).const_mul 1303)).sub_const 270 using 1
    ring
  rw [hd.deriv]
  have h0 := hx.1
  have h1 := hx.2
  have h4 : x^4 ≤ x^3 := pow_le_pow_of_le_one h0.le h1.le (by decide)
  have h5 : x^5 ≤ x^3 := pow_le_pow_of_le_one h0.le h1.le (by decide)
  linarith [sq_nonneg x,pow_nonneg h0.le 3,pow_nonneg h0.le 6]

theorem half_root : ∃! h ∈ Ioo (18/100 : ℝ) (19/100), halfP h = 0 := by
  have hc : Continuous halfP := by unfold halfP; fun_prop
  have hm := half_increasing
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (18:ℝ)/100 ≤ 19/100)
    hc.continuousOn (show (0:ℝ) ∈ Icc (halfP (18/100)) (halfP (19/100)) by norm_num [halfP])
  have ht : x ∈ Ioo (18/100:ℝ) (19/100) := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩ <;> intro h <;>
      subst x <;> norm_num [halfP] at he
  have sub : Ioo (18/100 : ℝ) (19/100) ⊆ Icc (0:ℝ) 1 :=
    fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  exact ⟨x,⟨ht,he⟩,fun y hy => hm.injOn (sub hy.1) (sub ht) (hy.2.trans he.symm)⟩

def halfPoint (r h : ℝ) : Config := ⟨Real.sqrt r,-Real.sqrt r,r*h,r*h⟩

theorem half_family {r h : ℝ} (hr : 0 < r) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    loss ⟨1/2,1,1/100⟩ (halfPoint r h) = 1/3+(halfU h*r^2-halfV h*r)/600 := by
  have hp : Admissible ⟨1/2,1,1/100⟩ := by norm_num [Admissible,RayDomain]
  have hch : closedChamber (weakCode .common) 1 (-1) (1-(1-h)) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith
  obtain ⟨u,v⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) one_ne_zero hch
  have e := scale_identity hp one_pos (one_div_pos.mpr hr) (1-h) (1-h) 0
  have he : scalePoint 1 (1-h) (1-h) (1/r) = halfPoint r h := by
    have hs := Real.sqrt_pos.mpr hr
    have eq : r / Real.sqrt r = Real.sqrt r := (div_eq_iff hs.ne').mpr
      (by rw [← sq,Real.sq_sqrt hr.le])
    simp [scalePoint,chartMap,halfPoint,neg_div,eq,mul_comm]
  rw [he] at e
  norm_num at e
  rw [u,v] at e
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,
    halfU,halfV,vVal,muVal,qVal] at e ⊢
  apply mul_left_cancel₀ (show (r^2)⁻¹ ≠ 0 by positivity)
  rw [e]
  field_simp
  ring

theorem half_positive {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 < halfU x ∧ 0 < halfV x := by
  have h := hx.1
  have h3 : x^3 ≤ x^2 := pow_le_pow_of_le_one h hx.2 (by decide)
  have h4 : x^4 ≤ x^2 := pow_le_pow_of_le_one h hx.2 (by decide)
  unfold halfU halfV
  constructor <;> linarith [sq_nonneg x,pow_nonneg h 3,pow_nonneg h 4]

def halfScore (x : ℝ) := halfV x ^ 2 / halfU x

theorem half_score_deriv {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt halfScore (-100*halfV x*halfP x/(halfU x)^2) x := by
  have hu : HasDerivAt halfU (-100*x^3+600*x^2+1500*x+400) x := by
    unfold halfU
    convert ((((((hasDerivAt_id' x).pow 4).const_mul (-25)).add
      (((hasDerivAt_id' x).pow 3).const_mul 200)).add
      (((hasDerivAt_id' x).pow 2).const_mul 750)).add
      ((hasDerivAt_id' x).const_mul 400)).add_const 137 using 1
    ring
  have hv : HasDerivAt halfV (100*x^3-300*x^2+300*x+500) x := by
    unfold halfV
    convert ((((((hasDerivAt_id' x).pow 4).const_mul 25).sub
      (((hasDerivAt_id' x).pow 3).const_mul 100)).add
      (((hasDerivAt_id' x).pow 2).const_mul 150)).add
      ((hasDerivAt_id' x).const_mul 500)).add_const 275 using 1
    ring
  unfold halfScore
  convert (hv.pow 2).div hu (half_positive hx).1.ne' using 1
  unfold halfP halfU halfV
  ring

#print axioms halfU
#print axioms halfV
#print axioms halfP
#print axioms half_increasing
#print axioms half_root
#print axioms halfPoint
#print axioms half_family
#print axioms half_positive
#print axioms halfScore
#print axioms half_score_deriv

end
end MaisO51
