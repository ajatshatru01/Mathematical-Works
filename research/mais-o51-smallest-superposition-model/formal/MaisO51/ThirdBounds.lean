import MaisO51.ThirdPolynomial
import MaisO51.ThirdSides
import MaisO51.ThirdLowData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem third_domain : Admissible thirdP := by norm_num [thirdP,Admissible,RayDomain]

theorem thirdAff_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    thirdAff d h k = shapeAffine thirdP d h (10949195/100000000) := by
    norm_num [thirdAff,thirdAffData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,thirdP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem thirdCommon_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    thirdCommon d h k = shapeDisc thirdP .common d h (d*k) (10949195/100000000) := by
    norm_num [thirdCommon,thirdTensor,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,thirdP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem thirdMix_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    thirdMix d h k = shapeDisc thirdP .mixed d h (d+(1-d)*k) (10949195/100000000) := by
    norm_num [thirdMix,thirdMixData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,thirdP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem thirdLow_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    thirdLow d h k = shapeDisc thirdP .common d h (d*k) (10949/100000) := by
    norm_num [thirdLow,thirdLowData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,thirdP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem third_trial {z : Config} (hw : Winner thirdP z) :
    loss thirdP z < 10949195/100000000 := by
  obtain ⟨y,hy⟩ := fixed_third
  exact lt_of_le_of_lt (hw y) hy

theorem third_order {d h k T : ℝ} {i : WeakKind} (hd : 0 < d) (hd' : d < 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : Winner thirdP (scalePoint (1/d) h k T)) :
    i = .common ∧ k ∈ Icc (0:ℝ) d ∧ h ∈ Icc (0:ℝ) 1 := by
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have a : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'.le⟩
  have b : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hn := shape_negative third_domain hd ht hs hu
    (by norm_num [shapeC,thirdP,qVal]) (third_trial hw)
  cases i with
  | affine =>
    have he := shape_aff_negative third_domain hd ht hs hu
      (by norm_num [shapeC,thirdP,qVal]) (third_trial hw)
    have hp := thirdAffPos1 a b
    rw [thirdAff_eq hd] at hp
    exact (lt_asymm he hp).elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    exact ⟨rfl,hk,hh⟩
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hd'.le),
        (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hk.2])⟩
    have hp := thirdMixPos1 a b (k:=(k-d)/(1-d)) (by simpa using e)
    rw [thirdMix_eq hd,mul_div_cancel₀ _ (sub_pos.mpr hd').ne',show d+(k-d) = k by ring] at hp
    exact (lt_asymm hn hp).elim

#print axioms third_domain
#print axioms thirdAff_eq
#print axioms thirdCommon_eq
#print axioms thirdMix_eq
#print axioms thirdLow_eq
#print axioms third_trial
#print axioms third_order

end
end MaisO51
