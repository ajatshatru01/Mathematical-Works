import MaisO51.RayTrial

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem ray_forward {a b t l m d h k : ℝ} {i : WeakKind}
    (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) (hb : rayTrialBox a b t)
    (ht : 0 < rayCompare (coAt 0) 1 i d h k a b t (rayC m)) :
    0 < shapeDisc (coAt l) i d h k m := by
  have he : shapeDisc (coAt l) i d h k m =
      rayCompare (coAt 0) 1 i d h k a b t (rayC m) +
        d^2*(rayF (rayC m) a b t + 8*rayC m*l) := by
    simp only [shapeDisc,shapeC,shapeA,shapeB,rayCompare,rayC,qVal,coAt]
    ring
  rw [he]
  have h := ray_trial hp hm hb
  exact add_pos_of_pos_of_nonneg ht (mul_nonneg (sq_nonneg _) h)

theorem ray_reverse {a b t l m d h k : ℝ} {i : WeakKind}
    (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) (hb : rayTrialBox a b t)
    (ht : 0 < rayCompare (dual (coAt 0)) (9/10) i d h k a b t (rayC m)) :
    0 < shapeDisc (dual (coAt l)) i d h k (m/(9/10)) := by
  have he : shapeDisc (dual (coAt l)) i d h k (m/(9/10)) =
      rayCompare (dual (coAt 0)) (9/10) i d h k a b t (rayC m) +
        d^2*(rayF (rayC m) a b t + 8*rayC m*l)/(9/10)^2 := by
    simp only [shapeDisc,shapeC,shapeA,shapeB,rayCompare,rayC,qVal,dual,coAt]
    ring
  rw [he]
  have h := ray_trial hp hm hb
  exact add_pos_of_pos_of_nonneg ht (div_nonneg (mul_nonneg (sq_nonneg _) h) (sq_nonneg _))

def raySides (l m : ℝ) := chamberGap (dual (coAt l)) (m/(9/10)) ∧
  ∀ d h k : ℝ, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
    0 < shapeDisc (coAt l) .mixed d h (d+(1-d)*k) m

theorem ray_sides_of_compare {l m a b t : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hb : rayTrialBox a b t)
    (fm : ∀ {d h k : ℝ}, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
      0 < rayCompare (coAt 0) 1 .mixed d h (d+(1-d)*k) a b t (rayC m))
    (rm : ∀ {d h k : ℝ}, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
      0 < rayCompare (dual (coAt 0)) (9/10) .mixed d h (d+(1-d)*k) a b t (rayC m))
    (rk : ∀ {d h k : ℝ}, 0 < d → d ≤ 1 → h ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 →
      0 < rayCompare (dual (coAt 0)) (9/10) .common d h (d*k) a b t (rayC m)) :
    raySides l m := by
  constructor
  · intro d h k hd hu hh hk
    exact ⟨ray_reverse hp hm hb (rk hd hu hh hk),ray_reverse hp hm hb (rm hd hu hh hk)⟩
  · intro d h k hd hu hh hk
    exact ray_forward hp hm hb (fm hd hu hh hk)

#print axioms ray_forward
#print axioms ray_reverse
#print axioms raySides
#print axioms ray_sides_of_compare

end
end MaisO51
