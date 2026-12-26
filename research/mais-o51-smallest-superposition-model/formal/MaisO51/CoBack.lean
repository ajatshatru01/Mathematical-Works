import MaisO51.CoShape
import MaisO51.CoBackData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coBackA_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    coBackA d h k = shapeAffine coQ d h (7/75) := by
    norm_num [coBackA,coBackAData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,coQ,coHi,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem coBackK_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    coBackK d h k = shapeDisc coQ .common d h (d*k) (7/75) := by
    norm_num [coBackK,coBackKData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,coQ,coHi,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem coBackM_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    coBackM d h k = shapeDisc coQ .mixed d h (d+(1-d)*k) (7/75) := by
    norm_num [coBackM,coBackMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,coQ,coHi,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem coBack_order {d h k T : ℝ} {i : WeakKind} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : loss coQ (scalePoint (1/d) h k T) ≤ (7/75)) :
    False := by
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have a : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have b : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hn := shape_nonpos co_domain.2 hd ht hs hu
    (by norm_num [shapeC,coQ,coHi,qVal]) hw
  cases i with
  | affine =>
    have he := shape_aff_nonpos co_domain.2 hd ht hs hu
      (by norm_num [shapeC,coQ,coHi,qVal]) hw
    have hp := coBackAPos1 a b (k:=0) (by norm_num)
    rw [coBackA_eq hd] at hp
    exact ((not_lt.mpr he) hp).elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    have hp := coBackKPos1 a b (k:=k/d) (by simpa using e)
    rw [coBackK_eq hd,mul_div_cancel₀ _ hd.ne'] at hp
    exact ((not_lt.mpr hn) hp).elim
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    rcases hd'.eq_or_lt with e|hd'
    · have hc : k = d := le_antisymm (hk.2.trans e.ge) hk.1
      have hp := coBackMPos1 a b (k:=0) (by norm_num)
      rw [coBackM_eq hd,mul_zero,add_zero] at hp
      rw [hc] at hn
      exact (not_lt.mpr hn) hp
    have e : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hd'.le),
        (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hk.2])⟩
    have hp := coBackMPos1 a b (k:=(k-d)/(1-d)) (by simpa using e)
    rw [coBackM_eq hd,mul_div_cancel₀ _ (sub_pos.mpr hd').ne',show d+(k-d) = k by ring] at hp
    exact (not_lt.mpr hn) hp

#print axioms coBackA_eq
#print axioms coBackK_eq
#print axioms coBackM_eq
#print axioms coBack_order

end
end MaisO51
