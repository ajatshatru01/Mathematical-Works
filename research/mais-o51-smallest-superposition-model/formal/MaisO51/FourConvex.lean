import MaisO51.FourCurvature
import MaisO51.FourDeriv

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem fourUnique {d h k a b c m : ℝ} (hx : fourBox d h k) (hy : fourBox a b c)
    (hm : m ∈ Icc (103/10000:ℝ) (10364756/1000000000))
    (he : ∀ r s z, fourBox r s z → 0 ≤ fourValue r s z m)
    (hx' : fourValue d h k m ≤ 0) (hy' : fourValue a b c m ≤ 0) : d = a ∧ h = b ∧ k = c := by
  by_contra hn
  let u := a-d
  let v := b-h
  let w := c-k
  have hv : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra! e
    exact hn ⟨(sub_eq_zero.mp e.1).symm,(sub_eq_zero.mp e.2.1).symm,(sub_eq_zero.mp e.2.2).symm⟩
  let D := fun t : ℝ => d+t*u
  let H := fun t : ℝ => h+t*v
  let K := fun t : ℝ => k+t*w
  have dh (t : ℝ) : HasDerivAt D u t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const u).const_add d)
  have hh (t : ℝ) : HasDerivAt H v t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add h)
  have hk (t : ℝ) : HasDerivAt K w t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const w).const_add k)
  have box (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fourBox (D t) (H t) (K t) := by
    have aux {x y l r : ℝ} (h0 : x ∈ Icc l r) (h1 : y ∈ Icc l r) :
        x+t*(y-x) ∈ Icc l r := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.1),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.2),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.2)]
    exact ⟨aux hx.1 hy.1,aux hx.2.1 hy.2.1,aux hx.2.2 hy.2.2⟩
  let f := fun t => fourValue (D t) (H t) (K t) m
  have hf : StrictConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t =>
        (fourValue_deriv (dh t) (hh t) (hk t) m).continuousAt).continuousOn
    intro t ht
    have e : deriv f = fun x => fourX (D x) (H x) (K x) m*u+fourY (D x) (H x) (K x) m*v+fourZ (D x) (H x) (K x) m*w :=
      funext fun x => (fourValue_deriv (dh x) (hh x) (hk x) m).deriv
    change 0 < deriv (deriv f) t
    rw [e,((((fourX_deriv (dh t) (hh t) (hk t) m).mul_const u).add
      ((fourY_deriv (dh t) (hh t) (hk t) m).mul_const v)).add
      ((fourZ_deriv (dh t) (hh t) (hk t) m).mul_const w)).deriv]
    exact four_curve (box t ht) hm hv
  have h0 : f 0 ≤ 0 := by simpa [f,D,H,K] using hx'
  have h1 : f 1 ≤ 0 := by simpa [f,D,H,K,u,v,w] using hy'
  have hp := hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  norm_num at hp
  have hn' : 0 ≤ f (1/2) := he _ _ _ (box (1/2) (by norm_num))
  linarith

#print axioms fourUnique

end
end MaisO51
