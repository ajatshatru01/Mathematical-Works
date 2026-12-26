import MaisO51.RayMatrix0
import MaisO51.RayConvex

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

theorem win0p0H_pd : rayPD (Icc (48/64:ℝ) (53/64)) (Icc (54/64:ℝ) (56/64)) (Icc (60/64:ℝ) (63/64)) (127/750) := by
  intro d h k hb u v w hn
  obtain ⟨hd,hh,hk⟩ := hb
  have he : matEval win0p0H (boxPowers d) (boxPowers h) (boxPowers k) u v w =
      140625 * rayQuad d h k (127/750) u v w := by
    norm_num [matEval,win0p0H,boxEval,boxPowers,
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
  refine mat_box win0p0HCheck ?_ ?_ ?_ hn
  · apply box_matrix_test 48 53 64 <;> norm_num <;> linarith [hd.1,hd.2]
  · apply box_matrix_test 54 56 64 <;> norm_num <;> linarith [hh.1,hh.2]
  · apply box_matrix_test 60 63 64 <;> norm_num <;> linarith [hk.1,hk.2]

theorem win0p1H_pd : rayPD (Icc (48/64:ℝ) (53/64)) (Icc (54/64:ℝ) (56/64)) (Icc (60/64:ℝ) (63/64)) (17/100) := by
  intro d h k hb u v w hn
  obtain ⟨hd,hh,hk⟩ := hb
  have he : matEval win0p1H (boxPowers d) (boxPowers h) (boxPowers k) u v w =
      140625 * rayQuad d h k (17/100) u v w := by
    norm_num [matEval,win0p1H,boxEval,boxPowers,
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
  refine mat_box win0p1HCheck ?_ ?_ ?_ hn
  · apply box_matrix_test 48 53 64 <;> norm_num <;> linarith [hd.1,hd.2]
  · apply box_matrix_test 54 56 64 <;> norm_num <;> linarith [hh.1,hh.2]
  · apply box_matrix_test 60 63 64 <;> norm_num <;> linarith [hk.1,hk.2]

#print axioms win0p0H_pd
#print axioms win0p1H_pd

end
end MaisO51
