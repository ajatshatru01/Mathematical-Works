import MaisO51.FifthDeriv
import MaisO51.FifthHessian

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def fifthRect (d h : ℝ) :=
  d ∈ Icc (1/5:ℝ) (21/100) ∧ h ∈ Icc (61/100:ℝ) (16/25)

theorem fifthCurvature {d h m u v : ℝ} (hb : fifthRect d h)
    (hm : m ∈ Icc (106/1000:ℝ) (106592617/1000000000)) (hn : u ≠ 0 ∨ v ≠ 0) :
    0 < (fiveXX d h m*u+fiveXY d h m*v)*u+(fiveXY d h m*u+fiveYY d h m*v)*v := by
  let k := (106592617-1000000000*m)/592617
  have hk : k ∈ Icc (0/1:ℝ) (1/1) := by
    unfold k
    constructor <;> linarith [hm.1,hm.2]
  have hm' : m = (106592617-592617*k)/1000000000 := by unfold k; ring
  have e0 (x : ℝ) : fifthDD d h x =
      fiveXX d h ((106592617-592617*x)/1000000000)-4/5*fiveXY d h ((106592617-592617*x)/1000000000) := by
    norm_num [fifthDD,fifthDDData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fiveXX,fiveXY]
    ring
  have h0 := fifthDDPos1 hb.1 hb.2 hk
  rw [e0,← hm'] at h0
  have e1 (x : ℝ) : fifthHH d h x =
      fiveYY d h ((106592617-592617*x)/1000000000)-5/4*fiveXY d h ((106592617-592617*x)/1000000000) := by
    norm_num [fifthHH,fifthHHData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fiveYY,fiveXY]
    ring
  have h1 := fifthHHPos1 hb.1 hb.2 hk
  rw [e1,← hm'] at h1
  have e2 (x : ℝ) : fifthCross d h x =
      fiveXY d h ((106592617-592617*x)/1000000000) := by
    norm_num [fifthCross,fifthCrossData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      fiveXY]
    ring
  have h2 := fifthCrossPos1 hb.1 hb.2 hk
  rw [e2,← hm'] at h2
  have e : 0 < (fiveXX d h m-4/5*fiveXY d h m)*u^2 +
      (fiveYY d h m-5/4*fiveXY d h m)*v^2 := by
    rcases hn with hn|hn
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 (sq_pos_of_ne_zero hn))
        (mul_nonneg h1.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0.le (sq_nonneg _))
        (mul_pos h1 (sq_pos_of_ne_zero hn))
  linarith only [e,mul_nonneg h2.le (sq_nonneg (4*u+5*v))]

theorem fifthUnique {d h a b m : ℝ} (hx : fifthRect d h) (hy : fifthRect a b)
    (hm : m ∈ Icc (106/1000:ℝ) (106592617/1000000000))
    (he : ∀ r s, fifthRect r s → 0 ≤ fifthF r s m)
    (hx' : fifthF d h m ≤ 0) (hy' : fifthF a b m ≤ 0) : d = a ∧ h = b := by
  by_contra hn
  let u := a-d
  let v := b-h
  have hv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! e
    exact hn ⟨(sub_eq_zero.mp e.1).symm,(sub_eq_zero.mp e.2).symm⟩
  let D := fun t : ℝ => d+t*u
  let H := fun t : ℝ => h+t*v
  have dh (t : ℝ) : HasDerivAt D u t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const u).const_add d)
  have hh (t : ℝ) : HasDerivAt H v t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add h)
  have box (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fifthRect (D t) (H t) := by
    have aux {x y l r : ℝ} (h0 : x ∈ Icc l r) (h1 : y ∈ Icc l r) :
        x+t*(y-x) ∈ Icc l r := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.1),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.2),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.2)]
    exact ⟨aux hx.1 hy.1,aux hx.2 hy.2⟩
  let f := fun t => fiveValue (D t) (H t) m
  have hf : StrictConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (fiveValue_deriv (dh t) (hh t) m).continuousAt).continuousOn
    intro t ht
    have e : deriv f = fun x => fiveD (D x) (H x) m*u+fiveH (D x) (H x) m*v :=
      funext fun x => (fiveValue_deriv (dh x) (hh x) m).deriv
    change 0 < deriv (deriv f) t
    rw [e,(((fiveD_deriv (dh t) (hh t) m).mul_const u).add
      ((fiveH_deriv (dh t) (hh t) m).mul_const v)).deriv]
    exact fifthCurvature (box t ht) hm hv
  have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t = fifthF (D t) (H t) m :=
    (five_eq (lt_of_lt_of_le (by norm_num) (box t ht).1.1) _ _).symm
  have h0 : f 0 ≤ 0 := by rw [e 0 (by norm_num)]; simpa [D,H] using hx'
  have h1 : f 1 ≤ 0 := by rw [e 1 (by norm_num)]; simpa [D,H,u,v] using hy'
  have hp := hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  norm_num at hp
  have hn' := he _ _ (box (1/2) (by norm_num))
  rw [← e _ (by norm_num)] at hn'
  linarith

#print axioms fifthRect
#print axioms fifthCurvature
#print axioms fifthUnique

end
end MaisO51
