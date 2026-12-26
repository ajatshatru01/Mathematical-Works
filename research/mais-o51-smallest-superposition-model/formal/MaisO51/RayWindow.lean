import MaisO51.RayLocate

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def rayInside (D H K : Set ℝ) (d h k : ℝ) := d ∈ D ∧ h ∈ H ∧ k ∈ K

def rayWindow (x : ℝ) (D H K : Set ℝ) :=
  ∀ d h k : ℝ, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
    rayInside D H K d h k ∨
    ∃ a b r, rayTrialBox a b r ∧ rayF x a b r < rayF x d h k

theorem ray_window_at {x y z a b r : ℝ} {D H K : Set ℝ} (hy : y ∈ Icc x z)
    (ht : rayTrialBox a b r)
    (e₁ : ∀ {d h k : ℝ}, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
      0 < rayCompare (coAt 0) 1 .common d h (d*k) a b r x ∨ rayInside D H K d h k)
    (e₂ : ∀ {d h k : ℝ}, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
      0 < rayCompare (coAt 0) 1 .common d h (d*k) a b r z ∨ rayInside D H K d h k) :
    rayWindow y D H K := by
  intro d h k hd hu hh hk
  rcases e₁ hd hu hh hk with h1|h1
  · rcases e₂ hd hu hh hk with h2|h2
    · right
      refine ⟨a,b,r,ht,?_⟩
      have hv := ray_interpolate hy h1 h2
      simp only [rayCompare,div_one,one_pow] at hv
      exact sub_pos.mp (pos_of_mul_pos_right hv (sq_nonneg d))
    · exact Or.inl h2
  · exact Or.inl h1

def rayStrict (x : ℝ) (D H K : Set ℝ) :=
  ∀ d h k a b r, rayInside D H K d h k → rayInside D H K a b r →
    d ≠ a ∨ h ≠ b ∨ k ≠ r →
    rayF x ((d+a)/2) ((h+b)/2) ((k+r)/2) < (rayF x d h k + rayF x a b r)/2

def rayUniqueAt (x : ℝ) :=
  ∃ D H K : Set ℝ, rayWindow x D H K ∧ rayStrict x D H K ∧
    ∀ d h k a b r, rayInside D H K d h k → rayInside D H K a b r →
      rayTrialBox ((d+a)/2) ((h+b)/2) ((k+r)/2)

theorem ray_unique_at {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (side : raySides l m) (un : rayUniqueAt (rayC m)) :
    (representatives (coAt l)).Subsingleton := by
  obtain ⟨D,H,K,hw,hs,ht⟩ := un
  have box {d h k : ℝ} (hd : 0 < d) (hu : d < 1) (hh : h ∈ Icc (0:ℝ) 1)
      (hk : k ∈ Icc (0:ℝ) 1) (hn : rayF (rayC m) d h k + 8*rayC m*l ≤ 0) :
      rayInside D H K d h k := by
    rcases hw d h k hd hu.le hh hk with hb|⟨a,b,r,hb,he⟩
    · exact hb
    · linarith only [ray_trial hp hm hb,he,hn]
  intro x hx y hy
  obtain ⟨d,h,k,T,hd,hu,hh,hk,ex,fx,gx⟩ := ray_locate hp hm side hx
  obtain ⟨a,b,r,U,ha,hv,hb,hr,ey,fy,gy⟩ := ray_locate hp hm side hy
  have bx := box hd hu hh hk fx
  have by' := box ha hv hb hr fy
  have e : d = a ∧ h = b ∧ k = r := by
    by_contra! hne
    have he : d ≠ a ∨ h ≠ b ∨ k ≠ r := by tauto
    linarith only [hs _ _ _ _ _ _ bx by' he,ray_trial hp hm (ht _ _ _ _ _ _ bx by'),fx,fy]
  obtain ⟨rfl,rfl,rfl⟩ := e
  have hc := (rayC_bounds hp hm).1
  unfold rayC at hc
  have hC : 0 < shapeC (coAt l) m := by norm_num [shapeC,coAt,qVal]; linarith
  have eu : T = U := mul_left_cancel₀ (by positivity : 2*shapeC (coAt l) m ≠ 0) (gx.trans gy.symm)
  subst U
  exact ex.symm.trans ey

#print axioms rayInside
#print axioms rayWindow
#print axioms ray_window_at
#print axioms rayStrict
#print axioms rayUniqueAt
#print axioms ray_unique_at

end
end MaisO51
