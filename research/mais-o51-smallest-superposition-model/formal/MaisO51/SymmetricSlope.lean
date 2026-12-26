import MaisO51.SymmetricTurn
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem symDerEq {f : ℝ → ℝ} {a b t : ℝ}
    (h : HasDerivAt f a t) (e : b = a) : HasDerivAt f b t := e.symm ▸ h

theorem symmetricA_der (q x : ℝ) : HasDerivAt (symmetricA q) (slopeA q x) x := by
  unfold symmetricA slopeA
  convert (((((((((((hasDerivAt_const x (-1 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 4)).add
      (((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 3))).add
      ((hasDerivAt_const x (-6 : ℝ)).mul ((hasDerivAt_const x q).pow 2))).add
      (((hasDerivAt_const x (-4 : ℝ)).mul (hasDerivAt_const x q)).mul ((hasDerivAt_id' x).pow 3))).add
      ((hasDerivAt_const x (8 : ℝ)).mul (hasDerivAt_const x q))).add
      ((hasDerivAt_const x (12 : ℝ)).mul ((hasDerivAt_id' x).pow 2))).add
      ((hasDerivAt_const x (-24 : ℝ)).mul (hasDerivAt_id' x))).add
      (hasDerivAt_const x (12 : ℝ))).div_const 12) using 1
  all_goals first | (ext; ring) | ring

theorem symmetricB_der (q x : ℝ) : HasDerivAt (symmetricB q) (slopeB q x) x := by
  unfold symmetricB slopeB
  convert (((((((hasDerivAt_const x (1 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 4)).add
      ((hasDerivAt_const x (-6 : ℝ)).mul ((hasDerivAt_const x q).pow 2))).add
      (((hasDerivAt_const x (-12 : ℝ)).mul (hasDerivAt_const x q)).mul (hasDerivAt_id' x))).add
      ((hasDerivAt_const x (20 : ℝ)).mul (hasDerivAt_const x q))).div_const 12) using 1
  all_goals first | (ext; ring) | ring

theorem slopeA_der (q x : ℝ) : HasDerivAt (slopeA q) (secondA q x) x := by
  unfold slopeA secondA
  convert ((((((((hasDerivAt_const x (-1 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 3)).add
      (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 2))).add
      (((hasDerivAt_const x (-3 : ℝ)).mul (hasDerivAt_const x q)).mul ((hasDerivAt_id' x).pow 2))).add
      ((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_id' x))).add
      (hasDerivAt_const x (-6 : ℝ))).div_const 3) using 1
  all_goals first | (ext; ring) | ring

theorem slopeB_der (q x : ℝ) : HasDerivAt (slopeB q) (secondB q x) x := by
  unfold slopeB secondB
  convert (((((hasDerivAt_const x (1 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 3)).add
      ((hasDerivAt_const x (-3 : ℝ)).mul (hasDerivAt_const x q))).div_const 3) using 1
  all_goals first | (ext; ring) | ring

theorem turnW_der (q x : ℝ) : HasDerivAt (turnW q) (turnD q x) x := by
  unfold turnW turnD
  convert ((((((((((((((((((((((((hasDerivAt_const x (-4 : ℝ)).mul ((hasDerivAt_const x q).pow 4)).mul ((hasDerivAt_id' x).pow 9)).add
      (((hasDerivAt_const x (15 : ℝ)).mul ((hasDerivAt_const x q).pow 4)).mul ((hasDerivAt_id' x).pow 8))).add
      (((hasDerivAt_const x (-18 : ℝ)).mul ((hasDerivAt_const x q).pow 4)).mul ((hasDerivAt_id' x).pow 4))).add
      (((hasDerivAt_const x (-15 : ℝ)).mul ((hasDerivAt_const x q).pow 3)).mul ((hasDerivAt_id' x).pow 8))).add
      (((hasDerivAt_const x (15 : ℝ)).mul ((hasDerivAt_const x q).pow 3)).mul ((hasDerivAt_id' x).pow 6))).add
      (((hasDerivAt_const x (-90 : ℝ)).mul ((hasDerivAt_const x q).pow 3)).mul ((hasDerivAt_id' x).pow 5))).add
      (((hasDerivAt_const x (78 : ℝ)).mul ((hasDerivAt_const x q).pow 3)).mul ((hasDerivAt_id' x).pow 4))).add
      (((hasDerivAt_const x (54 : ℝ)).mul ((hasDerivAt_const x q).pow 3)).mul ((hasDerivAt_id' x).pow 2))).add
      (((hasDerivAt_const x (-108 : ℝ)).mul ((hasDerivAt_const x q).pow 3)).mul (hasDerivAt_id' x))).add
      (((hasDerivAt_const x (36 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 7))).add
      (((hasDerivAt_const x (-42 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 6))).add
      (((hasDerivAt_const x (90 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 5))).add
      (((hasDerivAt_const x (-60 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 4))).add
      (((hasDerivAt_const x (-180 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul ((hasDerivAt_id' x).pow 2))).add
      (((hasDerivAt_const x (468 : ℝ)).mul ((hasDerivAt_const x q).pow 2)).mul (hasDerivAt_id' x))).add
      (((hasDerivAt_const x (-270 : ℝ)).mul (hasDerivAt_const x q)).mul ((hasDerivAt_id' x).pow 4))).add
      (((hasDerivAt_const x (600 : ℝ)).mul (hasDerivAt_const x q)).mul ((hasDerivAt_id' x).pow 3))).add
      (((hasDerivAt_const x (-252 : ℝ)).mul (hasDerivAt_const x q)).mul ((hasDerivAt_id' x).pow 2))).add
      (((hasDerivAt_const x (-360 : ℝ)).mul (hasDerivAt_const x q)).mul (hasDerivAt_id' x))).add
      ((hasDerivAt_const x (-108 : ℝ)).mul (hasDerivAt_const x q))).add
      (hasDerivAt_const x (144 : ℝ))).div_const 108) using 1
  ring

def turnWeight (q x : ℝ) := 1+q^3/3*(1-x^2)

theorem turnWeight_pos {q x : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < turnWeight q x := by
  have h := hq.1
  have e : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  unfold turnWeight
  positivity

def turnScaled (q x : ℝ) := turnW q x / Real.sqrt (turnWeight q x ^ 9)

theorem turnScaled_nonzero {q x : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (turnScaled q) x ∧ deriv (turnScaled q) x ≠ 0 := by
  have h := turnWeight_pos hq hx
  have hp : 0 < turnWeight q x ^ 9 := by positivity
  have hs := Real.sqrt_pos.mpr hp
  have d : HasDerivAt (turnWeight q) (-(q^3/3)*(2*x)) x := by
    unfold turnWeight
    refine symDerEq (((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul (q^3/3)).const_add 1) ?_
    ring
  have hd := (turnW_der q x).div ((d.pow 9).sqrt hp.ne') hs.ne'
  refine ⟨hd.differentiableAt,?_⟩
  rw [show deriv (turnScaled q) x = _ from hd.deriv]
  intro hn
  have hv := (div_eq_zero_iff.mp hn).resolve_right (by positivity)
  have he := Real.sq_sqrt hp.le
  field_simp at hv
  have hc := mul_neg_of_pos_of_neg (pow_pos h 8) (sym_turn_neg hq hx)
  unfold turnWeight at he hv hc
  linarith only [hc,hv,congrArg (fun t => turnD q x*t) he]

theorem turn_zero_unique {q a b : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (hb : b < 1) (hab : a < b) (ea : turnW q a = 0) (eb : turnW q b = 0) : False := by
  have hh : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hf : ContinuousOn (turnScaled q) (Icc a b) :=
    fun x hx => (turnScaled_nonzero hq (hh hx)).1.continuousAt.continuousWithinAt
  have e : turnScaled q a = turnScaled q b := by simp [turnScaled,ea,eb]
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_zero (f':=deriv (turnScaled q)) hab hf e
    (fun _ h => (turnScaled_nonzero hq (hh (Ioo_subset_Icc_self h))).1.hasDerivAt)
  exact (turnScaled_nonzero hq (hh (Ioo_subset_Icc_self hx))).2 he

#print axioms symDerEq
#print axioms symmetricA_der
#print axioms symmetricB_der
#print axioms slopeA_der
#print axioms slopeB_der
#print axioms turnW_der
#print axioms turnWeight
#print axioms turnWeight_pos
#print axioms turnScaled
#print axioms turnScaled_nonzero
#print axioms turn_zero_unique

end
end MaisO51
