import MaisO51.CoQuad
import MaisO51.CoTaylor
import MaisO51.CoDeriv

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_lower {d h k a b c : ℝ} (hx : coBox d h k) (hy : coBox a b c) :
    coValue d h k + (coX d h k*(a-d)+coY d h k*(b-h)+coZ d h k*(c-k)) +
      ((a-d)^2+(b-h)^2+(c-k)^2)/1000/2 ≤ coValue a b c := by
  let u := a-d
  let v := b-h
  let w := c-k
  let D := fun t : ℝ => d+t*u
  let H := fun t : ℝ => h+t*v
  let K := fun t : ℝ => k+t*w
  have dh (t : ℝ) : HasDerivAt D u t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const u).const_add d)
  have hh (t : ℝ) : HasDerivAt H v t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add h)
  have hk (t : ℝ) : HasDerivAt K w t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const w).const_add k)
  have box (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : coBox (D t) (H t) (K t) := by
    have aux {x y l r : ℝ} (h0 : x ∈ Icc l r) (h1 : y ∈ Icc l r) :
        x+t*(y-x) ∈ Icc l r := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.1),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.2),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.2)]
    exact ⟨aux hx.1 hy.1,aux hx.2.1 hy.2.1,aux hx.2.2 hy.2.2⟩
  let f := fun t => coValue (D t) (H t) (K t)
  let g := fun t => coX (D t) (H t) (K t)*u+coY (D t) (H t) (K t)*v+coZ (D t) (H t) (K t)*w
  have df (t : ℝ) : HasDerivAt f (g t) t := coValue_deriv (dh t) (hh t) (hk t)
  have dg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ z, HasDerivAt g z t ∧ (u^2+v^2+w^2)/1000 ≤ z := by
    refine ⟨_,?_,co_quad_bound (box t ht) u v w⟩
    exact (((coX_deriv (dh t) (hh t) (hk t)).mul_const u).add
      ((coY_deriv (dh t) (hh t) (hk t)).mul_const v)).add
      ((coZ_deriv (dh t) (hh t) (hk t)).mul_const w)
  simpa [f,g,D,H,K,u,v,w] using co_taylor df dg

def coD : ℝ := 38980072296897/50000000000000
def coH : ℝ := 86048961298229/100000000000000
def coK : ℝ := 24178327932789/25000000000000

theorem co_center : 500*((coX coD coH coK)^2+(coY coD coH coK)^2+(coZ coD coH coK)^2) <
    coValue coD coH coK := by
  norm_num [coValue,coX,coY,coZ,coD,coH,coK]

theorem co_local {d h k : ℝ} (hb : coBox d h k) : 0 < coCommon d h k := by
  have hc : coBox coD coH coK := by norm_num [coBox,coD,coH,coK]
  rw [co_eval]
  linarith only [co_lower hc hb,co_center,
    sq_nonneg (d-coD+1000*coX coD coH coK),
    sq_nonneg (h-coH+1000*coY coD coH coK),
    sq_nonneg (k-coK+1000*coZ coD coH coK)]

#print axioms co_lower
#print axioms coD
#print axioms coH
#print axioms coK
#print axioms co_center
#print axioms co_local

end
end MaisO51
