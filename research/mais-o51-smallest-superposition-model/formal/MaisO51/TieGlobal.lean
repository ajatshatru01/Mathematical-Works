import MaisO51.TieLocal
import MaisO51.TieSides
import MaisO51.TieOuter

namespace MaisO51
noncomputable section
open Set

theorem tie_equal_weights {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0) : ∀ z, Representative ⟨3/5,1,tieValue a⟩ z → |z.w₁| = |z.w₂| := by
  have hp : Admissible ⟨3/5,1,tieValue a⟩ :=
    ⟨⟨by norm_num,by norm_num,one_pos⟩,lt_trans (by norm_num) (tie_lower ha he)⟩
  apply equal_shape_reduction hp (by norm_num [dual])
  intro i d h k T hd hd' ht hs hu hw
  obtain ⟨hn,hg⟩ := tie_winner_gap ha he hd ht hw hs hu
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  cases i with
  | affine => exact not_le.mpr hg (affine_tie_pos hd hd'.le hh k).le
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    exact not_le.mpr hg (mixed_tie_pos hd hd' hh hk).le
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    obtain ⟨aa,b,c⟩ := common_tie_near hd hd'.le hh hk hg
    have hl := tieLocal_delta (l:=tieValue a) aa hd' b c
    have hx : (h+k)/2 ∈ Icc (0:ℝ) 1 := by
      constructor <;> linarith [b.1,b.2,c.1,c.2]
    have hz := tie_diagonal ha he hx
    exact not_le.mpr hl (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ d^4)
      (sub_nonpos.mpr (hn.trans hz)))

theorem tie_global {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0) :
    Cut (3/5) 1 (tieValue a) ∧
    MinimumAt ⟨3/5,1,tieValue a⟩ (axisValue (3/5) 1) ∧
    (∀ z, Winner ⟨3/5,1,tieValue a⟩ z ↔
      axisFamily (3/5) 1 z ∨ SameOrbit (halfPoint (tieScale a) (1-a)) z) ∧
    (winners ⟨3/5,1,tieValue a⟩).ncard = 6 := by
  have h := tie_equal_weights ha he
  have H := (tie_global_iff ha he).mpr h
  let x := halfPoint (tieScale a) (1-a)
  have hl : 0 < tieValue a := lt_trans (by norm_num) (tie_lower ha he)
  have hp : Admissible ⟨3/5,1,tieValue a⟩ := ⟨⟨by norm_num,by norm_num,one_pos⟩,hl⟩
  obtain ⟨hr,hv,hc⟩ := tie_witness ha he
  have hw := (H x).mpr (Or.inr (Or.inl rfl))
  have hm : MinimumAt ⟨3/5,1,tieValue a⟩ (axisValue (3/5) 1) := ⟨x,hw,hv⟩
  refine ⟨?_,hm,H,?_⟩
  · have ht := cut_sup (S:=3/5) (I:=1) hp.1
    have aux (c : ℝ) (hc' : Cut (3/5) 1 c) : Cut (3/5) 1 (tieValue a) := by
      suffices e : tieValue a = c by rw [e]; exact hc'
      refine le_antisymm (hc c hc') (le_of_not_gt ?_)
      intro e
      obtain ⟨_,z,hz⟩ := (hc'.2 _ hl).mpr e
      exact not_lt.mpr (hv.symm.le.trans (hw z)) hz
    exact aux _ ht
  · have hs := Real.sqrt_pos.mpr hr
    have e : representatives ⟨3/5,1,tieValue a⟩ = {x} := by
      ext z
      constructor
      · intro hz
        exact tie_symmetric_rep ha he hz (h z hz)
      · intro hz
        change z = x at hz
        subst z
        exact ⟨hw,by simp [Axis,x,halfPoint,hs.ne'],hs⟩
    have hf : (representatives ⟨3/5,1,tieValue a⟩).Finite := by rw [e]; exact finite_singleton _
    rw [winner_count hp hf,e]
    simp [AxisCount,hm]

#print axioms tie_equal_weights
#print axioms tie_global

end
end MaisO51
