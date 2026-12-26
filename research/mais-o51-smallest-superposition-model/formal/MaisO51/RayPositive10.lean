import MaisO51.RayMatrix10
import MaisO51.RayConvex
import MaisO51.RayOuter10

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

theorem win10p0H_pd : rayPD (Icc (60/64:ℝ) (64/64)) (Icc (59/64:ℝ) (63/64)) (Icc (59/64:ℝ) (64/64)) (99/500) := by
  intro d h k hb u v w hn
  obtain ⟨hd,hh,hk⟩ := hb
  have he : matEval win10p0H (boxPowers d) (boxPowers h) (boxPowers k) u v w =
      140625 * rayQuad d h k (99/500) u v w := by
    norm_num [matEval,win10p0H,boxEval,boxPowers,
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
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 140625 by norm_num)
  rw [← he]
  refine mat_box win10p0HCheck ?_ ?_ ?_ hn
  · apply box_matrix_test 60 64 64 <;> norm_num <;> linarith [hd.1,hd.2]
  · apply box_matrix_test 59 63 64 <;> norm_num <;> linarith [hh.1,hh.2]
  · apply box_matrix_test 59 64 64 <;> norm_num <;> linarith [hk.1,hk.2]

theorem win10p1H_pd : rayPD (Icc (60/64:ℝ) (64/64)) (Icc (59/64:ℝ) (63/64)) (Icc (59/64:ℝ) (64/64)) (411/2000) := by
  intro d h k hb u v w hn
  obtain ⟨hd,hh,hk⟩ := hb
  have he : matEval win10p1H (boxPowers d) (boxPowers h) (boxPowers k) u v w =
      562500 * rayQuad d h k (411/2000) u v w := by
    norm_num [matEval,win10p1H,boxEval,boxPowers,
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
  refine mat_box win10p1HCheck ?_ ?_ ?_ hn
  · apply box_matrix_test 60 64 64 <;> norm_num <;> linarith [hd.1,hd.2]
  · apply box_matrix_test 59 63 64 <;> norm_num <;> linarith [hh.1,hh.2]
  · apply box_matrix_test 59 64 64 <;> norm_num <;> linarith [hk.1,hk.2]


theorem ray_unique10 {m : ℝ} (hm : m ∈ Icc (99/500:ℝ) (411/2000)) : rayUniqueAt m := by
  refine ⟨(Icc (60/64:ℝ) (64/64)), (Icc (59/64:ℝ) (63/64)), (Icc (59/64:ℝ) (64/64)),win10_proof hm,
    rayPD_strict (by norm_num) (rayPD_between hm win10p0H_pd win10p1H_pd),?_⟩
  intro d h k a b r hx hy
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩ := hx
  obtain ⟨⟨g1,g2⟩,⟨g3,g4⟩,⟨g5,g6⟩⟩ := hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms win10p0H_pd
#print axioms win10p1H_pd
#print axioms ray_unique10

end
end MaisO51
