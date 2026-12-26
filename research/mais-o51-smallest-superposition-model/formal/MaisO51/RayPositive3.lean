import MaisO51.RayMatrix3
import MaisO51.RayConvex
import MaisO51.RayOuter3

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

theorem win3p0H_pd : rayPD (Icc (52/64:ℝ) (56/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) (343/2000) := by
  intro d h k hb u v w hn
  obtain ⟨hd,hh,hk⟩ := hb
  have he : matEval win3p0H (boxPowers d) (boxPowers h) (boxPowers k) u v w =
      562500 * rayQuad d h k (343/2000) u v w := by
    norm_num [matEval,win3p0H,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl,
      rayQuad,matForm,rhXX,rhXY,rhXZ,rhYY,rhYZ,rhZZ]
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 562500 by norm_num)
  rw [← he]
  refine mat_box win3p0HCheck ?_ ?_ ?_ hn
  · apply box_matrix_test 52 56 64 <;> norm_num <;> linarith [hd.1,hd.2]
  · apply box_matrix_test 54 56 64 <;> norm_num <;> linarith [hh.1,hh.2]
  · apply box_matrix_test 59 62 64 <;> norm_num <;> linarith [hk.1,hk.2]

theorem win3p1H_pd : rayPD (Icc (52/64:ℝ) (56/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) (69/400) := by
  intro d h k hb u v w hn
  obtain ⟨hd,hh,hk⟩ := hb
  have he : matEval win3p1H (boxPowers d) (boxPowers h) (boxPowers k) u v w =
      562500 * rayQuad d h k (69/400) u v w := by
    norm_num [matEval,win3p1H,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      show (2 : Fin 6).val = 2 from rfl,
      show (3 : Fin 6).val = 3 from rfl,
      show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl,
      rayQuad,matForm,rhXX,rhXY,rhXZ,rhYY,rhYZ,rhZZ]
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 562500 by norm_num)
  rw [← he]
  refine mat_box win3p1HCheck ?_ ?_ ?_ hn
  · apply box_matrix_test 52 56 64 <;> norm_num <;> linarith [hd.1,hd.2]
  · apply box_matrix_test 54 56 64 <;> norm_num <;> linarith [hh.1,hh.2]
  · apply box_matrix_test 59 62 64 <;> norm_num <;> linarith [hk.1,hk.2]


theorem ray_unique3 {m : ℝ} (hm : m ∈ Icc (343/2000:ℝ) (69/400)) : rayUniqueAt m := by
  refine ⟨(Icc (52/64:ℝ) (56/64)), (Icc (54/64:ℝ) (56/64)), (Icc (59/64:ℝ) (62/64)),win3_proof hm,
    rayPD_strict (by norm_num) (rayPD_between hm win3p0H_pd win3p1H_pd),?_⟩
  intro d h k a b r hx hy
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := hx
  obtain ⟨⟨g1,g2⟩,⟨g3,g4⟩,⟨g5,g6⟩⟩ := hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms win3p0H_pd
#print axioms win3p1H_pd
#print axioms ray_unique3

end
end MaisO51
