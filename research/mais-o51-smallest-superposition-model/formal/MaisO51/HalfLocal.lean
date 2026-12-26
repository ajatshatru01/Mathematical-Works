import MaisO51.HalfShape
import MaisO51.LocalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def halfDelta (d h k C : ℝ) :=
  d^4*(pairGap .common d h k C - pairGap .common 1 ((h+k)/2) ((h+k)/2) C)

theorem lower_delta {d h k : ℝ} (hd : d ∈ Icc (9/10:ℝ) 1) (hd' : d < 1)
    (hh : h ∈ Icc (3/4:ℝ) (7/8)) (hk : k ∈ Icc (3/4:ℝ) (7/8)) :
    0 < halfDelta d h k (727/3000) := by
  have ha : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have he : halfDelta d h k (727/3000) =
      (d-1)^2 * lowerRatio d h k + d^4*(h-k)^2 * lowerBias d h k +
      5/16 * d^2 * (d-1+8/5*d*(h-k))^2 * lowerCross d h k := by
    norm_num [halfDelta,lowerRatio,lowerRatioData,lowerBias,lowerBiasData,lowerCross,lowerCrossData,
      boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      pairGap,pairA,pairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have hm : d ∈ Icc (9/10:ℝ) (1/1) := by simpa using hd
  have hn := sq_pos_of_ne_zero (sub_ne_zero.mpr hd'.ne)
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hn (lowerRatioPos1 hm hh hk))
      (mul_nonneg (by positivity) (lowerBiasPos1 hm hh hk).le))
    (mul_nonneg (by positivity) (lowerCrossPos1 hm hh hk).le)

theorem upper_delta {d h k : ℝ} (hd : d ∈ Icc (9/10:ℝ) 1) (hd' : d < 1)
    (hh : h ∈ Icc (3/4:ℝ) (7/8)) (hk : k ∈ Icc (3/4:ℝ) (7/8)) :
    0 < halfDelta d h k (1/3) := by
  have ha : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have he : halfDelta d h k (1/3) =
      (d-1)^2 * upperRatio d h k + d^4*(h-k)^2 * upperBias d h k +
      5/16 * d^2 * (d-1+8/5*d*(h-k))^2 * upperCross d h k := by
    norm_num [halfDelta,upperRatio,upperRatioData,upperBias,upperBiasData,upperCross,upperCrossData,
      boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      pairGap,pairA,pairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have hm : d ∈ Icc (9/10:ℝ) (1/1) := by simpa using hd
  have hn := sq_pos_of_ne_zero (sub_ne_zero.mpr hd'.ne)
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hn (upperRatioPos1 hm hh hk))
      (mul_nonneg (by positivity) (upperBiasPos1 hm hh hk).le))
    (mul_nonneg (by positivity) (upperCrossPos1 hm hh hk).le)

theorem local_delta {d h k C : ℝ} (hd : d ∈ Icc (9/10:ℝ) 1) (hd' : d < 1)
    (hh : h ∈ Icc (3/4:ℝ) (7/8)) (hk : k ∈ Icc (3/4:ℝ) (7/8))
    (hc : 727/3000 < C ∧ C ≤ 1/3) : 0 < halfDelta d h k C := by
  have he : (1/3-727/3000)*halfDelta d h k C =
      (1/3-C)*halfDelta d h k (727/3000)+(C-727/3000)*halfDelta d h k (1/3) := by
    unfold halfDelta pairGap
    ring
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 1/3-727/3000 by norm_num)
  rw [he]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hc.2) (lower_delta hd hd' hh hk).le)
    (mul_pos (sub_pos.mpr hc.1) (upper_delta hd hd' hh hk))

#print axioms halfDelta
#print axioms lower_delta
#print axioms upper_delta
#print axioms local_delta

end
end MaisO51
