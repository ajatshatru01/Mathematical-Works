import MaisO51.FourShape
import MaisO51.FourReverseData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem rvAff_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rvAff d h k = shapeAffine fourQ d h (5182378/100000000) := by
    norm_num [rvAff,rvAffData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,fourQ,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem rvCom_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rvCom d h k = shapeDisc fourQ .common d h (d*k) (5182378/100000000) := by
    norm_num [rvCom,rvComData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,fourQ,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem rvMix_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rvMix d h k = shapeDisc fourQ .mixed d h (d+(1-d)*k) (5182378/100000000) := by
    norm_num [rvMix,rvMixData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,fourQ,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem rv_order {d h k T : ℝ} {i : WeakKind} (hd : 0 < d) (hd' : d < 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : Winner fourQ (scalePoint (1/d) h k T)) :
    False := by
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have a : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'.le⟩
  have b : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hn := shape_negative four_domain.2 hd ht hs hu
    (by norm_num [shapeC,fourQ,qVal]) (backward_trial hw)
  cases i with
  | affine =>
    have he := shape_aff_negative four_domain.2 hd ht hs hu
      (by norm_num [shapeC,fourQ,qVal]) (backward_trial hw)
    have hp := rvAffPos1 a b (k:=0) (by norm_num)
    rw [rvAff_eq hd] at hp
    exact (lt_asymm he hp).elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    have hp := rvComPos1 a b (k:=k/d) (by simpa using e)
    rw [rvCom_eq hd,mul_div_cancel₀ _ hd.ne'] at hp
    exact (lt_asymm hn hp).elim
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hd'.le),
        (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hk.2])⟩
    have hp := rvMixPos1 a b (k:=(k-d)/(1-d)) (by simpa using e)
    rw [rvMix_eq hd,mul_div_cancel₀ _ (sub_pos.mpr hd').ne',show d+(k-d) = k by ring] at hp
    exact lt_asymm hn hp

theorem four_orientation {z : Config} (hz : Representative fourQ z) :
    |z.w₁| < |z.w₂| := by
  apply lt_of_not_ge
  intro e
  have h := e.lt_of_ne (four_fifths_point.2.2.1 z hz.1).symm
  have ho : z.w₂^2 < z.w₁^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  obtain ⟨i,r,x,k,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape four_domain.2 hz ho.le
  have hlt : 1 < r := hr.lt_of_ne (by
    intro he
    rw [← he] at ha hb
    rw [ha,hb,div_one] at ho
    exact lt_irrefl _ ho)
  have hd : 0 < r := by linarith
  have hn := rv_order (h:=x) (k:=k) (i:=i) (one_div_pos.mpr hd) ((div_lt_one hd).mpr hlt) ht
  rw [one_div_one_div,hz'] at hn
  exact hn hs hu hz.1

#print axioms rvAff_eq
#print axioms rvCom_eq
#print axioms rvMix_eq
#print axioms rv_order
#print axioms four_orientation

end
end MaisO51
