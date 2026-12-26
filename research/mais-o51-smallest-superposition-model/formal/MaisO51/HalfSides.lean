import MaisO51.HalfShape
import MaisO51.MixedBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem affine_half_pos {d h : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hh : h ∈ Icc (0:ℝ) 1) (k : ℝ) :
    0 < pairGap .affine d h k (727/3000) := by
  let A := chartA .common (1/2) (1/d) h + 5/48*(d^2+1) + 1/50
  let B := chartB .common (1/2) (1/d) h + 2*(5/48)*d
  let R : ℝ := 4*(727/3000-1/16)
  let o := offset (1/2) d k
  have he : boxEval halfAffineTensor (boxPowers d) (boxPowers h) (boxPowers 0) =
      7200000*d^2*(R*A-B^2) := by
    norm_num [A,B,R,halfAffineTensor,boxEval,boxPowers,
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
  have hp := box_sound (unit_box ⟨hd.le,hd'⟩) (unit_box hh)
    (unit_box (x:=0) (by norm_num)) half_affine_check
  rw [he] at hp
  have hn := pos_of_mul_pos_right hp (by positivity)
  have e : R*pairGap .affine d h k (727/3000) =
      4*(727/3000)*(R*A-B^2)+(R*o+B/2)^2 := by
    norm_num [pairGap,pairA,pairB,A,B,R,o,chartA,chartB,affineA,affineB,rowVariance]
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ R by unfold R; norm_num)
  rw [e]
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hn) (sq_nonneg _)

theorem mixed_half_pos {d h k : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hh : h ∈ Icc (0:ℝ) 1) (hk : k ∈ Icc d 1) :
    0 < pairGap .mixed d h k (727/3000) := by
  have he (u : ℝ) : mixedShape d h u = d^2*pairGap .mixed d h (d+(1-d)*u) (727/3000) := by
    norm_num [mixedShape,mixedShapeData,boxEval,boxPowers,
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
  have ht := sub_pos.mpr hd'
  have hu : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hk.1) ht.le,(div_le_one ht).mpr (by linarith [hk.2])⟩
  have hp := mixedShapePos1 (d:=d) (h:=h) (k:=(k-d)/(1-d))
    (by norm_num; exact ⟨hd.le,hd'.le⟩) (by simpa using hh) (by simpa using hu)
  rw [he,mul_div_cancel₀ _ ht.ne',show d+(k-d) = k by ring] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

#print axioms affine_half_pos
#print axioms mixed_half_pos

end
end MaisO51
