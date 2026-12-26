import MaisO51.TieShape
import MaisO51.TieSidesData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem affine_tie_pos {d h : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hh : h ∈ Icc (0:ℝ) 1) (k : ℝ) :
    0 < tiePairGap .affine d h k (33386/1000000) := by
  let A := chartA .common (3/5) (1/d) h + 7/75*(d^2+1) + 2*(33386/1000000)
  let B := chartB .common (3/5) (1/d) h + 2*(7/75)*d
  let R : ℝ := 4*(13/75-1/25)
  let o := offset (2/5) d k
  have he : tieAffine d h 0 = (R*A-B^2) := by
    norm_num [A,B,R,tieAffine,tieAffineData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring
  have hn : 0 < R*A-B^2 := by
    rw [← he]
    exact tieAffinePos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by norm_num)
  have e : R*tiePairGap .affine d h k (33386/1000000) =
      4*(13/75)*(R*A-B^2)+(R*o+2*B/5)^2 := by
    norm_num [tiePairGap,tiePairA,tiePairB,A,B,R,o,chartA,chartB,affineA,affineB,rowVariance]
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ R by unfold R; norm_num)
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hn) (sq_nonneg _)

theorem mixed_tie_pos {d h k : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc d 1) :
    0 < tiePairGap .mixed d h k (33386/1000000) := by
  have he (u : ℝ) : tieMixed d h u = d^2*tiePairGap .mixed d h (d+(1-d)*u) (33386/1000000) := by
    norm_num [tieMixed,tieMixedData,boxEval,boxPowers,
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
  have ht := sub_pos.mpr hd'
  have hu : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hk.1) ht.le,(div_le_one ht).mpr (by linarith [hk.2])⟩
  have hp := tieMixedPos1 (d:=d) (h:=h) (k:=(k-d)/(1-d))
    (by norm_num; exact ⟨hd.le,hd'.le⟩) (by simpa using hh) (by simpa using hu)
  rw [he,mul_div_cancel₀ _ ht.ne',show d+(k-d) = k by ring] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

#print axioms affine_tie_pos
#print axioms mixed_tie_pos

end
end MaisO51
