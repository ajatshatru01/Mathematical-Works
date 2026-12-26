import MaisO51.RayGradient
import MaisO51.MatrixBox

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def rayQuad (d h k m u v w : ℝ) :=
  matForm (rhXX d h k m) (rhXY d h k m) (rhXZ d h k m)
    (rhYY d h k m) (rhYZ d h k m) (rhZZ d h k m) u v w

def rayPD (D H K : Set ℝ) (m : ℝ) :=
  ∀ d h k, rayInside D H K d h k → ∀ u v w : ℝ,
    u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 → 0 < rayQuad d h k m u v w

theorem rayPD_between {D H K : Set ℝ} {x y z : ℝ} (hy : y ∈ Icc x z)
    (hx : rayPD D H K x) (hz : rayPD D H K z) : rayPD D H K y := by
  rcases hy.1.eq_or_lt with he|he
  · rwa [← he]
  intro d h k hb u v w hn
  have hpos := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hy.2) (hx d h k hb u v w hn).le)
    (mul_pos (sub_pos.mpr he) (hz d h k hb u v w hn))
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (hy.1.trans hy.2))
  convert hpos using 1
  unfold rayQuad matForm rhXX rhXY rhXZ rhYY rhYZ rhZZ
  ring

theorem rayPD_strict {l₁ l₂ l₃ r₁ r₂ r₃ m : ℝ} (hl : 0 < l₁)
    (hp : rayPD (Icc l₁ r₁) (Icc l₂ r₂) (Icc l₃ r₃) m) :
    rayStrict m (Icc l₁ r₁) (Icc l₂ r₂) (Icc l₃ r₃) := by
  intro d h k a b c hx hy hn
  let u := a-d
  let v := b-h
  let w := c-k
  have hv : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
    by_contra! e
    rcases hn with h1|h1|h1
    · exact h1 (sub_eq_zero.mp e.1).symm
    · exact h1 (sub_eq_zero.mp e.2.1).symm
    · exact h1 (sub_eq_zero.mp e.2.2).symm
  let D := fun t : ℝ => d+t*u
  let H := fun t : ℝ => h+t*v
  let K := fun t : ℝ => k+t*w
  have dh (t : ℝ) : HasDerivAt D u t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const u).const_add d)
  have hh (t : ℝ) : HasDerivAt H v t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const v).const_add h)
  have hk (t : ℝ) : HasDerivAt K w t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const w).const_add k)
  have box (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : rayInside (Icc l₁ r₁) (Icc l₂ r₂) (Icc l₃ r₃) (D t) (H t) (K t) := by
    have aux {x y l r : ℝ} (h0 : x ∈ Icc l r) (h1 : y ∈ Icc l r) :
        x+t*(y-x) ∈ Icc l r := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.1),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h0.2),
          mul_nonneg ht.1 (sub_nonneg.mpr h1.2)]
    exact ⟨aux hx.1 hy.1,aux hx.2.1 hy.2.1,aux hx.2.2 hy.2.2⟩
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < D t := hl.trans_le (box t ht).1.1
  let f := fun t => rhN (D t) (H t) (K t) m/(D t)^2
  let g := fun t => (rhX (D t) (H t) (K t) m*u+rhY (D t) (H t) (K t) m*v+
    rhZ (D t) (H t) (K t) m*w)/(D t)^3
  have df (t : ℝ) (ht : 0 < D t) : HasDerivAt f (g t) t :=
    rhN_deriv (dh t) (hh t) (hk t) ht m
  have hf : StrictConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    · exact fun t ht => (df t (pos t ht)).continuousAt.continuousWithinAt
    intro t ht
    have hdt := pos t ht
    have e : deriv f =ᶠ[nhds t] g := by
      filter_upwards [(dh t).continuousAt.eventually (Ioi_mem_nhds hdt)] with s hs
      exact (df s hs).deriv
    change 0 < deriv (deriv f) t
    have dg : HasDerivAt g (rayQuad (D t) (H t) (K t) m u v w/(D t)^4) t := by
      unfold g
      have hX := (rhX_deriv (dh t) (hh t) (hk t) hdt m).mul_const u
      have hY := (rhY_deriv (dh t) (hh t) (hk t) hdt m).mul_const v
      have hZ := (rhZ_deriv (dh t) (hh t) (hk t) hdt m).mul_const w
      convert (hX.add hY).add hZ using 1
      · funext s
        ring
      · unfold rayQuad matForm
        ring
    rw [e.deriv_eq,dg.deriv]
    exact div_pos (hp _ _ _ (box t ht) u v w hv) (by positivity)
  have Hm := hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  norm_num at Hm
  have hd := hl.trans_le hx.1.1
  have ha := hl.trans_le hy.1.1
  rw [ray_poly_eq (by positivity : 0 < (d+a)/2),ray_poly_eq hd,ray_poly_eq ha]
  have he (x y : ℝ) : x+1/2*(y-x) = (x+y)/2 := by ring
  have ee (x y : ℝ) : x+(y-x) = y := by ring
  simp only [f,D,H,K,u,v,w,zero_mul,one_mul,add_zero,ee,he] at Hm
  linarith only [Hm]

#print axioms rayQuad
#print axioms rayPD
#print axioms rayPD_between
#print axioms rayPD_strict

end
end MaisO51
