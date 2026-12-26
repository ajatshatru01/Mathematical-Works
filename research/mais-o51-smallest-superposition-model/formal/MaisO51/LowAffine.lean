import MaisO51.LowSide

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem lcFL_eq (d h : ℝ) : lowAff (63/5000) d (3*h/4) = lcFL d h 0 := by
  norm_num [lcFL,lcFLData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      lowAff]
  ring

theorem lcFH_eq (d h l : ℝ) :
    lowAff l d ((3+h)/4) = lowAff l 0 ((3+h)/4) + d*lcFH d h 0 := by
  norm_num [lcFH,lcFHData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      lowAff]
  ring

theorem low_aff_pos {f : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (he : lowRootPoly f = 0)
    {d h : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hh : h ∈ Icc (0:ℝ) 1) :
    0 < shapeAffine (lowAt (lowPenalty f)) d h lowAxis := by
  rw [low_aff_eq hd]
  apply mul_pos (sq_pos_of_pos hd)
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  rcases le_total h (3/4:ℝ) with ht|ht
  · have hy : 4*h/3 ∈ Icc (0/1:ℝ) (1/1) := by
      constructor <;> linarith [hh.1]
    have g := lcFLPos1 hx hy (k:=0) (by norm_num)
    rw [← lcFL_eq,show 3*(4*h/3)/4 = h by ring] at g
    have e := (low_bounds hf he).2.1
    unfold lowAff at g ⊢
    linarith
  · have hy : 4*h-3 ∈ Icc (0/1:ℝ) (1/1) := by
      constructor <;> linarith [hh.2]
    have g := lcFHPos1 hx hy (k:=0) (by norm_num)
    have e := lcFH_eq d (4*h-3) (lowPenalty f)
    rw [show (3+(4*h-3))/4 = h by ring] at e
    rw [e]
    apply add_pos_of_nonneg_of_pos _ (mul_pos hd g)
    have et := low_tangent he (lowPenalty f) (1-h)
    rw [sub_sub_cancel,sub_self,mul_zero,zero_add] at et
    rw [et]
    have h0 := hf.1
    have h1 := sub_nonneg.mpr hh.2
    positivity

#print axioms lcFL_eq
#print axioms lcFH_eq
#print axioms low_aff_pos

end
end MaisO51
