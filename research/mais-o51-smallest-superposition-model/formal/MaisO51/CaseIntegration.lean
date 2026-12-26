import MaisO51.AsymmetricCases
import MaisO51.SymmetricTie
import MaisO51.QuantifierElimination
import MaisO51.SignStack
import MaisO51.AlgebraicCodes
import MaisO51.PivotMatrix

namespace MaisO51
noncomputable section
open Set

theorem tie_unique_symmetric {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5))
    (he : tieEquation a = 0) {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0:ℝ) 1) :
    loss ⟨3/5,1,tieValue a⟩ (halfPoint r (1-x)) ≤ axisValue (3/5) 1 ↔
      x = a ∧ r = tieScale a := by
  obtain ⟨_,hw,_⟩ := tie_witness ha he
  have hl := lt_trans (by norm_num : (0:ℝ)<1/30) (tie_lower ha he)
  constructor
  · intro h
    have hs := sub_nonpos.mpr h
    rw [tie_loss hl hr hx] at hs
    have hu := div_nonneg (sq_nonneg (13-r*(44-30*x+x^4))) (by norm_num : (0:ℝ) ≤ 975)
    have e : x = a := by
      by_contra hn
      have ht := sub_pos.mpr (tie_shape_max ha he hx hn)
      exact (not_lt.mpr hs) (add_pos_of_nonneg_of_pos hu (mul_pos (by positivity) ht))
    subst x
    refine ⟨rfl,?_⟩
    have hd : 0 < 44-30*a+a^4 := by linarith [hx.2,pow_nonneg hx.1 4]
    rw [tieScale,eq_div_iff hd.ne']
    by_contra hn
    have ht := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))
    rw [sub_self,mul_zero,add_zero] at hs
    exact (not_lt.mpr hs) (div_pos ht (by norm_num))
  · rintro ⟨rfl,rfl⟩
    exact hw.le

theorem tie_symmetric_rep {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5))
    (he : tieEquation a = 0) {z : Config}
    (hz : Representative ⟨3/5,1,tieValue a⟩ z) (hs : |z.w₁| = |z.w₂|) :
    z = halfPoint (tieScale a) (1-a) := by
  have hp : Admissible ⟨3/5,1,tieValue a⟩ :=
    ⟨⟨by norm_num,by norm_num,one_pos⟩,lt_trans (by norm_num) (tie_lower ha he)⟩
  obtain ⟨r,h,hr,hh,rfl⟩ := symmetric_representative hp hz hs
  have hl := winner_sublevel hp hz.1
  have hx : 1-h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  have hu := tie_unique_symmetric ha he hr hx
  rw [sub_sub_cancel] at hu
  obtain ⟨e,er⟩ := hu.mp hl
  rw [er,show h = 1-a by linarith]

theorem tie_global_iff {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5))
    (he : tieEquation a = 0) :
    (∀ z, Winner ⟨3/5,1,tieValue a⟩ z ↔
      axisFamily (3/5) 1 z ∨ SameOrbit (halfPoint (tieScale a) (1-a)) z) ↔
      ∀ z, Representative ⟨3/5,1,tieValue a⟩ z → |z.w₁| = |z.w₂| := by
  have hp : Admissible ⟨3/5,1,tieValue a⟩ :=
    ⟨⟨by norm_num,by norm_num,one_pos⟩,lt_trans (by norm_num) (tie_lower ha he)⟩
  have hv := (tie_witness ha he).2.1
  constructor
  · intro H z hz
    rcases (H z).mp hz.1 with h|h
    · exact (hz.2.1 (axis_family_value hp z h).1).elim
    rcases h with rfl|rfl <;> simp [halfPoint,flipWeights]
  intro H
  have aux (x) (hx : Winner ⟨3/5,1,tieValue a⟩ x) :
      (axisFamily (3/5) 1 x ∨ SameOrbit (halfPoint (tieScale a) (1-a)) x) ∧
      loss ⟨3/5,1,tieValue a⟩ x = axisValue (3/5) 1 := by
    by_cases ha' : Axis x
    · have eq := le_antisymm (winner_sublevel hp hx) (axis_lower hp x ha')
      exact ⟨Or.inl ((axis_family_exact hp x).mpr ⟨ha',eq⟩),eq⟩
    obtain ⟨y,⟨hy,h⟩,_⟩ := unique_representative hx ha'
    rw [tie_symmetric_rep ha he hy (H y hy)] at h
    exact ⟨Or.inr h,(orbit_value ⟨3/5,1,tieValue a⟩ h).trans hv⟩
  obtain ⟨x,hx⟩ := winner_exists hp
  have hm : MinimumAt ⟨3/5,1,tieValue a⟩ (axisValue (3/5) 1) := ⟨x,hx,(aux x hx).2⟩
  intro z
  refine ⟨fun hz => (aux z hz).1,fun h => (winner_at_value hm).mpr ?_⟩
  rcases h with h|h
  · exact (axis_family_value hp z h).2
  · exact (orbit_value ⟨3/5,1,tieValue a⟩ h).trans hv

theorem four_fifths_point : Superposition ⟨4/5,5,1/100⟩ ∧
    (∀ c, Cut (4/5) 5 c → 1/100 < c) ∧
    (∀ z, Winner ⟨4/5,5,1/100⟩ z → |z.w₁| ≠ |z.w₂|) ∧
    (winners ⟨4/5,5,1/100⟩).ncard = (winners ⟨4/5,1/5,1/500⟩).ncard := by
  have hp : Admissible ⟨4/5,5,1/100⟩ := by norm_num [Admissible,RayDomain]
  obtain ⟨hs,hc⟩ := beats_super hp fixed_four_fifths
  refine ⟨hs,hc,?_,?_⟩
  · intro z hz he
    have hn : ¬ Axis z := fun ha => hs ⟨z,hz,ha⟩
    have eq := (winner_structure hp hz hn).2.2.2.1 he
    norm_num at eq
  · have e := reciprocal_count hp
    norm_num [dual] at e ⊢
    exact e

theorem all_equal_tails {S c l : ℝ} (h0 : 0 < S) (h1 : S < 1)
    (hc : Cut S 1 c) (hl : c < l) :
    (∀ z, Winner ⟨S,1,l⟩ z ↔ axisFamily S 1 z) ∧ (winners ⟨S,1,l⟩).ncard = 4 :=
  by simpa using tail_count ⟨h0,h1,one_pos⟩ hc (hc.1.trans_lt hl) hl

theorem sparse_above {q c l : ℝ} (hq : 0 < q) (hu : q ≤ 1/12)
    (hc : Cut (1-q) q c) (hl : c < l) :
    (∀ z, Winner ⟨1-q,q,l⟩ z ↔ SameOrbit ⟨1,0,0,muVal (1-q)⟩ z) ∧
    (winners ⟨1-q,q,l⟩).ncard = 2 := by
  have h : RayDomain (1-q) q := ⟨by linarith,by linarith,hq⟩
  have h1 : q < 1 := by linarith
  simpa [axisFamily,h1.le,not_le.mpr h1,h1.ne] using tail_count h hc (hc.1.trans_lt hl) hl

#print axioms tie_unique_symmetric
#print axioms tie_symmetric_rep
#print axioms tie_global_iff
#print axioms four_fifths_point
#print axioms all_equal_tails
#print axioms sparse_above

end
end MaisO51
