import MaisO51.TieShape
import MaisO51.TieLocalData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def tieDelta (d h k C : ℝ) :=
  d^4*(tiePairGap .common d h k C - tiePairGap .common 1 ((h+k)/2) ((h+k)/2) C)

theorem tieLocal_delta {l d h k : ℝ} (hd : d ∈ Icc (19/20:ℝ) 1) (hd' : d < 1)
    (hh : h ∈ Icc (77/100:ℝ) (41/50)) (hk : k ∈ Icc (77/100:ℝ) (41/50)) :
    0 < tieDelta d h k l := by
  have ha : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  have he : tieDelta d h k l =
      (d-1)^2 * tieLocalRatio d h k + d^4*(h-k)^2 * tieLocalBias d h k +
      11/50 * d^2 * (d-1+25/11*d*(h-k))^2 * tieLocalCross d h k := by
    norm_num [tieDelta,tieLocalRatio,tieLocalRatioData,tieLocalBias,tieLocalBiasData,tieLocalCross,tieLocalCrossData,
      boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      tiePairGap,tiePairA,tiePairB,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have hm : d ∈ Icc (19/20:ℝ) (1/1) := by simpa using hd
  have hn := sq_pos_of_ne_zero (sub_ne_zero.mpr hd'.ne)
  rw [he]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hn (tieLocalRatioPos1 hm hh hk))
      (mul_nonneg (by positivity) (tieLocalBiasPos1 hm hh hk).le))
    (mul_nonneg (by positivity) (tieLocalCrossPos1 hm hh hk).le)

#print axioms tieDelta
#print axioms tieLocal_delta

end
end MaisO51
