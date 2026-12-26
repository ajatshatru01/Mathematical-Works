import MaisO51.HalfRestricted
import MaisO51.WinnerCount

namespace MaisO51
noncomputable section
open Set

def halfParams : Parameters := ⟨1/2,1,1/100⟩

theorem half_admissible : Admissible halfParams := by norm_num [Admissible,RayDomain,halfParams]

theorem half_winner_below {z : Config} (hw : Winner halfParams z) :
    loss halfParams z < 91/1000 ∧ ¬ Axis z := by
  obtain ⟨h,⟨hh,he⟩,_⟩ := half_root
  obtain ⟨_,hl,hv⟩ := half_candidate_value hh he
  have h' := (hw (halfPoint (halfScale h) h)).trans_lt (hl.trans_lt hv)
  refine ⟨h',fun ha => ?_⟩
  have a := axis_lower half_admissible z ha
  have e : axisValue halfParams.S halfParams.I = 5/48 := by
    norm_num [halfParams,axisValue,vVal,muVal,qVal]
  linarith only [a,h',e]

theorem symmetric_representative {p : Parameters} (hp : Admissible p) {z : Config}
    (hz : Representative p z) (hs : |z.w₁| = |z.w₂|) :
    ∃ r h : ℝ, 0 < r ∧ h ∈ Ioo (0:ℝ) 1 ∧ z = halfPoint r h := by
  have hx := hz.2.2
  have ht := winner_sign hp hz.1 hz.2.1
  have hy : z.w₂ < 0 := neg_of_mul_neg_right ht hx.le
  obtain ⟨hb,_,h⟩ := winner_bias_positive hp hz.1 hz.2.1
  have he := (h hs).1
  rw [abs_of_pos hx,abs_of_neg hy] at hs
  have hw : z.w₂ = -z.w₁ := by linarith
  have hu : z.b₁ < -(z.w₁*z.w₂) := by
    obtain ⟨⟨j,k⟩,⟨_,hc⟩,_⟩ := canonical_chart hp hz.1 hz.2.1
    cases j
    · exact hc.2.2.2.2.2.2.1
    · have hh : z.w₁^2 < z.w₂^2 := hc.1
      rw [hw,neg_sq] at hh
      exact (lt_irrefl _ hh).elim
  have hr := sq_pos_of_pos hx
  have hlt : z.b₁ < z.w₁^2 := by rw [hw] at hu; linarith
  refine ⟨z.w₁^2,z.b₁/z.w₁^2,hr,⟨div_pos hb hr,(div_lt_one hr).mpr hlt⟩,?_⟩
  rw [halfPoint,Real.sqrt_sq hx.le,mul_div_cancel₀ _ hr.ne',← hw]
  cases z
  simp only at he
  simp [he]

theorem half_rep_unique {h : ℝ} (hh : h ∈ Ioo (18/100:ℝ) (19/100)) (he : halfP h = 0)
    {z : Config} (hz : Representative halfParams z) (hs : |z.w₁| = |z.w₂|) :
    z = halfPoint (halfScale h) h := by
  obtain ⟨r,x,hr,hx,rfl⟩ := symmetric_representative half_admissible hz hs
  have e := (hz.1 (halfPoint (halfScale h) h)).trans_eq (half_candidate_value hh he).2.1
  have h' : h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨rfl,rfl⟩ := (half_symmetric_optimum h' he hr (Ioo_subset_Icc_self hx)).mp e
  rfl

theorem half_global_iff {h : ℝ} (hh : h ∈ Ioo (18/100:ℝ) (19/100)) (he : halfP h = 0) :
    (∀ z, Winner halfParams z ↔ SameOrbit (halfPoint (halfScale h) h) z) ↔
      ∀ z, Representative halfParams z → |z.w₁| = |z.w₂| := by
  constructor
  · intro H z hz
    rcases (H z).mp hz.1 with rfl|rfl <;> simp [flipWeights,halfPoint]
  intro H
  have all (z) (hz : Winner halfParams z) : SameOrbit (halfPoint (halfScale h) h) z := by
    obtain ⟨x,⟨hx,e⟩,_⟩ := unique_representative hz (half_winner_below hz).2
    rwa [half_rep_unique hh he hx (H x hx)] at e
  intro z
  refine ⟨all z,fun h' => ?_⟩
  obtain ⟨x,hx⟩ := winner_exists half_admissible
  intro y
  have e := orbit_value halfParams h'
  have e' := orbit_value halfParams (all x hx)
  linarith only [e,e',hx y]

#print axioms halfParams
#print axioms half_admissible
#print axioms half_winner_below
#print axioms symmetric_representative
#print axioms half_rep_unique
#print axioms half_global_iff

end
end MaisO51
