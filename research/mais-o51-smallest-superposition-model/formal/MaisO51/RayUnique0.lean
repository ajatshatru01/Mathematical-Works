import MaisO51.RayPositive0
import MaisO51.RayOuter0

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem ray_unique0 {m : ℝ} (hm : m ∈ Icc (127/750:ℝ) (17/100)) : rayUniqueAt m := by
  refine ⟨(Icc (48/64:ℝ) (53/64)), (Icc (54/64:ℝ) (56/64)), (Icc (60/64:ℝ) (63/64)),win0_proof hm,
    rayPD_strict (by norm_num) (rayPD_between hm win0p0H_pd win0p1H_pd),?_⟩
  intro d h k a b r hx hy
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := hx
  obtain ⟨⟨g1,g2⟩,⟨g3,g4⟩,⟨g5,g6⟩⟩ := hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms ray_unique0

end
end MaisO51
