import MaisO51.FourReverse
import MaisO51.FourSideData

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem fwAff_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    fwAff d h k = shapeAffine fourP d h (10364756/1000000000) := by
    norm_num [fwAff,fwAffData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,fourP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem fwCom_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    fwCom d h k = shapeDisc fourP .common d h (d*k) (10364756/1000000000) := by
    norm_num [fwCom,fwComData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,fourP,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem fw_order {d h k T : ℝ} {i : WeakKind} (hd : 0 < d) (hd' : d < 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : Winner fourP (scalePoint (1/d) h k T)) :
    i = .mixed ∧ k ∈ Icc d 1 ∧ h ∈ Icc (0:ℝ) 1 := by
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have a : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'.le⟩
  have b : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hn := shape_negative four_domain.1 hd ht hs hu
    (by norm_num [shapeC,fourP,qVal]) (forward_trial hw)
  cases i with
  | affine =>
    have he := shape_aff_negative four_domain.1 hd ht hs hu
      (by norm_num [shapeC,fourP,qVal]) (forward_trial hw)
    have hp := fwAffPos1 a b (k:=0) (by norm_num)
    rw [fwAff_eq hd] at hp
    exact (lt_asymm he hp).elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    have hp := fwComPos1 a b (k:=k/d) (by simpa using e)
    rw [fwCom_eq hd,mul_div_cancel₀ _ hd.ne'] at hp
    exact (lt_asymm hn hp).elim
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    exact ⟨rfl,hk,hh⟩

theorem four_forward_rep {z : Config} (hz : Representative fourP z) :
    ∃ d h k T, 0 < d ∧ d < 1 ∧ 0 < T ∧ scalePoint (1/d) h k T = z ∧
      h ∈ Icc (0:ℝ) 1 ∧ k ∈ Icc d 1 ∧
      closedChamber (weakCode .common) (1/d) (-1) (1-h) ∧
      closedChamber (weakCode .mixed) d (-1) (1-k) := by
  have hv := reverse_rep four_domain.1 hz
  rw [show dual fourP = fourQ by norm_num [fourP,fourQ,dual]] at hv
  have h : |z.w₂| < |z.w₁| := by
    simpa [reverseOrder,flipWeights,exchangeFeatures] using four_orientation hv
  have ho : z.w₂^2 < z.w₁^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  obtain ⟨i,r,x,k,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape four_domain.1 hz ho.le
  have hlt : 1 < r := hr.lt_of_ne (by
    intro he
    rw [← he] at ha hb
    rw [ha,hb,div_one] at ho
    exact lt_irrefl _ ho)
  have hd : 0 < r := by linarith
  have hn := fw_order (h:=x) (k:=k) (i:=i) (one_div_pos.mpr hd) ((div_lt_one hd).mpr hlt) ht
  rw [one_div_one_div,hz'] at hn
  obtain ⟨rfl,hk,hx⟩ := hn hs hu hz.1
  refine ⟨1/r,x,k,T,one_div_pos.mpr hd,(div_lt_one hd).mpr hlt,ht,?_,hx,hk,?_,hu⟩
  · rwa [one_div_one_div]
  · rwa [one_div_one_div]

#print axioms fwAff_eq
#print axioms fwCom_eq
#print axioms fw_order
#print axioms four_forward_rep

end
end MaisO51
