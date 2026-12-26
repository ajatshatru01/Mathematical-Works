import MaisO51.RayBounds
import MaisO51.RayAffineData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem raF_eq {d : ℝ} (hd : 0 < d) (l m h : ℝ) :
    shapeAffine (coAt l) d h m =
      d^2*raFBase d h 0+(rayC m-127/750)*raFSlope d h 0+
      d^2*((8*(rayC m-9/250))*l-(194/1000-rayC m)) := by
  norm_num [raFBase,raFBaseData,raFSlope,raFSlopeData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,rayC,coAt,qVal,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem raF_positive {d h l m : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) :
    0 < shapeAffine (coAt l) d h m := by
  obtain ⟨hc,ht⟩ := rayC_bounds hp hm
  have hl : 0 < l := hp.2
  have hg : 20000/18769 ≤ (8*(rayC m-9/250)) := by linarith
  have hn := sub_nonneg.mpr (ht.trans (mul_le_mul_of_nonneg_right hg hl.le))
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have hy : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have a := raFBasePos1 hx hy (k:=0) (by norm_num)
  have b := raFSlopePos1 hx hy (k:=0) (by norm_num)
  rw [raF_eq hd]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hd) a) (mul_nonneg (sub_nonneg.mpr hc) b.le))
    (mul_nonneg (sq_nonneg d) hn)

theorem raR_eq {d : ℝ} (hd : 0 < d) (l m h : ℝ) :
    shapeAffine (dual (coAt l)) d h (m/(9/10)) =
      raRBase d h 0+(rayC m-127/750)*raRSlope d h 0+
      d^2*((8*(rayC m-1/25)/(9/10)^2)*l-(194/1000-rayC m)) := by
  norm_num [raRBase,raRBaseData,raRSlope,raRSlopeData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,rayC,dual,coAt,qVal,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem raR_positive {d h l m : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) :
    0 < shapeAffine (dual (coAt l)) d h (m/(9/10)) := by
  obtain ⟨hc,ht⟩ := rayC_bounds hp hm
  have hl : 0 < l := hp.2
  have hg : 20000/18769 ≤ (8*(rayC m-1/25)/(9/10)^2) := by norm_num; linarith
  have hn := sub_nonneg.mpr (ht.trans (mul_le_mul_of_nonneg_right hg hl.le))
  have hx : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have hy : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have a := raRBasePos1 hx hy (k:=0) (by norm_num)
  have b := raRSlopePos1 hx hy (k:=0) (by norm_num)
  rw [raR_eq hd]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg a (mul_nonneg (sub_nonneg.mpr hc) b.le))
    (mul_nonneg (sq_nonneg d) hn)

#print axioms raF_eq
#print axioms raF_positive
#print axioms raR_eq
#print axioms raR_positive

end
end MaisO51
