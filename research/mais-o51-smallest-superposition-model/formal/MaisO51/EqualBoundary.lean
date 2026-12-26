import MaisO51.SymmetricOrbit

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def densePolynomial (x : ℝ) := 144*x^6-360*x^5+129*x^4-12*x^3-26*x^2-4*x+1

theorem dense_decreasing : StrictAntiOn densePolynomial (Icc (0:ℝ) 1) := by
  have hc : Continuous densePolynomial := by unfold densePolynomial; fun_prop
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hd : HasDerivAt densePolynomial
      (864*x^5-1800*x^4+516*x^3-36*x^2-52*x-4) x := by
    unfold densePolynomial
    refine symDerEq (((((((((hasDerivAt_id' x).pow 6).const_mul 144).sub
      (((hasDerivAt_id' x).pow 5).const_mul 360)).add
      (((hasDerivAt_id' x).pow 4).const_mul 129)).sub
      (((hasDerivAt_id' x).pow 3).const_mul 12)).sub
      (((hasDerivAt_id' x).pow 2).const_mul 26)).sub
      ((hasDerivAt_id' x).const_mul 4)).add_const 1) ?_
    ring
  rw [hd.deriv]
  have h0 := hx.1
  have h1 := sub_pos.mpr hx.2
  have he : 864*x^5-1800*x^4+516*x^3-36*x^2-52*x-4 =
      -(4*(1-x)^5+72*x*(1-x)^4+256*x^2*(1-x)^3+
        28*x^2*(1-x)*(1-2*x)^2+1076*x^4*(1-x)+512*x^5) := by ring
  rw [he]
  exact neg_neg_of_pos (by positivity)

theorem dense_root : ∃! x ∈ Ioo (0:ℝ) 1, densePolynomial x = 0 := by
  have hc : Continuous densePolynomial := by unfold densePolynomial; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (13355:ℝ)/100000 ≤ 13356/100000)
    hc.continuousOn (show (0:ℝ) ∈ Icc (densePolynomial (13356/100000))
      (densePolynomial (13355/100000)) by norm_num [densePolynomial])
  have hu : x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine ⟨x,⟨hu,he⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact dense_decreasing.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hu) (ey.trans he.symm)

theorem dense_root_bounds {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (he : densePolynomial x = 0) :
    x ∈ Ioo (13355/100000:ℝ) (13356/100000) := by
  have hh := Ioo_subset_Icc_self hx
  constructor
  · apply lt_of_not_ge
    intro hn
    have h := dense_decreasing.antitoneOn hh (by norm_num) hn
    rw [he] at h
    norm_num [densePolynomial] at h
  · apply lt_of_not_ge
    intro hn
    have h := dense_decreasing.antitoneOn (by norm_num) hh hn
    rw [he] at h
    norm_num [densePolynomial] at h

theorem sym_count_le_one {S l : ℝ} (hp : Admissible ⟨S,1,l⟩) :
    (symmetricReps ⟨S,1,l⟩).ncard ≤ 1 := by
  have hf : (symmetricReps ⟨S,1,l⟩).Finite := (winning_finiteness hp).1.subset fun _ hz => hz.1
  exact (ncard_le_one_iff hf).mpr fun hx hy => symmetric_singleton hp hx hy

open scoped Classical

theorem equal_ray_count {S c l : ℝ} (hs : RayDomain S 1) (hc : Cut S 1 c) (hl : 0 < l) :
    (winners ⟨S,1,l⟩).ncard =
      (if (symmetricReps ⟨S,1,l⟩).Nonempty then 2 else 0) +
      4*(strongReps ⟨S,1,l⟩).ncard + (if c ≤ l then 4 else 0) := by
  classical
  have hp : Admissible ⟨S,1,l⟩ := ⟨hs,hl⟩
  have hf : (symmetricReps ⟨S,1,l⟩).Finite := (winning_finiteness hp).1.subset fun _ hz => hz.1
  have ha : MinimumAt ⟨S,1,l⟩ (axisValue S 1) ↔ c ≤ l := by
    refine ⟨?_,cut_minimum hs hc hl⟩
    rintro ⟨z,hz,hv⟩
    apply le_of_not_gt
    intro he
    obtain ⟨_,y,hy⟩ := (hc.2 _ hl).mpr he
    exact not_lt.mpr (hv.symm.le.trans (hz y)) hy
  rw [equal_count hp rfl,ha,← ncard_pos hf]
  have h := sym_count_le_one hp
  split_ifs <;> omega

#print axioms densePolynomial
#print axioms dense_decreasing
#print axioms dense_root
#print axioms dense_root_bounds
#print axioms sym_count_le_one
#print axioms equal_ray_count

end
end MaisO51
