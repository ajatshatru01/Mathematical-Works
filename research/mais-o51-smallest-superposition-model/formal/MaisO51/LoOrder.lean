import MaisO51.LoGrid
import MaisO51.CoShape

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def loP : Parameters := ⟨3/5,9/10,coLo⟩
def loQ : Parameters := ⟨3/5,10/9,coLo/(9/10)⟩

theorem lo_domain : Admissible loP ∧ Admissible loQ := by
  norm_num [Admissible,RayDomain,loP,loQ,coLo]

theorem loBackA_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    loBackA d h k = shapeAffine loQ d h (7/75) := by
    norm_num [loBackA,loBackAData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,loQ,coLo,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem loBackK_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    loBackK d h k = shapeDisc loQ .common d h (d*k) (7/75) := by
    norm_num [loBackK,loBackKData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,loQ,coLo,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem loBackM_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    loBackM d h k = shapeDisc loQ .mixed d h (d+(1-d)*k) (7/75) := by
    norm_num [loBackM,loBackMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,loQ,coLo,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem loBack_order {d h k T : ℝ} {i : WeakKind} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : loss loQ (scalePoint (1/d) h k T) ≤ (7/75)) :
    False := by
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have a : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have b : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hn := shape_nonpos lo_domain.2 hd ht hs hu
    (by norm_num [shapeC,loQ,coLo,qVal]) hw
  cases i with
  | affine =>
    have he := shape_aff_nonpos lo_domain.2 hd ht hs hu
      (by norm_num [shapeC,loQ,coLo,qVal]) hw
    have hp := loBackAPos1 a b (k:=0) (by norm_num)
    rw [loBackA_eq hd] at hp
    exact ((not_lt.mpr he) hp).elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    have hp := loBackKPos1 a b (k:=k/d) (by simpa using e)
    rw [loBackK_eq hd,mul_div_cancel₀ _ hd.ne'] at hp
    exact ((not_lt.mpr hn) hp).elim
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    rcases hd'.eq_or_lt with e|hd'
    · have hc : k = d := le_antisymm (hk.2.trans e.ge) hk.1
      have hp := loBackMPos1 a b (k:=0) (by norm_num)
      rw [loBackM_eq hd,mul_zero,add_zero] at hp
      rw [hc] at hn
      exact (not_lt.mpr hn) hp
    have e : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hd'.le),
        (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hk.2])⟩
    have hp := loBackMPos1 a b (k:=(k-d)/(1-d)) (by simpa using e)
    rw [loBackM_eq hd,mul_div_cancel₀ _ (sub_pos.mpr hd').ne',show d+(k-d) = k by ring] at hp
    exact (not_lt.mpr hn) hp



theorem loFrontA_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    d^2*loFrontA d h k = shapeAffine loP d h (21/250) := by
    norm_num [loFrontA,loFrontAData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeAffine,shapeC,qVal,loP,coLo,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring_nf
    exact Or.inl trivial

theorem loFrontK_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    loCommon d h k = shapeDisc loP .common d h (d*k) (21/250) := by
    norm_num [loCommon,loCommonData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,loP,coLo,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem loFrontM_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    loFrontM d h k = shapeDisc loP .mixed d h (d+(1-d)*k) (21/250) := by
    norm_num [loFrontM,loFrontMData,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      shapeDisc,shapeA,shapeB,shapeC,qVal,loP,coLo,
      chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
    field_simp
    ring

theorem loFront_order {d h k T : ℝ} {i : WeakKind} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k))
    (hw : loss loP (scalePoint (1/d) h k T) ≤ (21/250)) :
    i = .common ∧ coBox d h (k/d) := by
  have hh : h ∈ Icc (0:ℝ) 1 := by
    simp [closedChamber,closedSide,weakCode] at hs
    constructor <;> linarith
  have a : d ∈ Icc (0/1:ℝ) (1/1) := by norm_num; exact ⟨hd.le,hd'⟩
  have b : h ∈ Icc (0/1:ℝ) (1/1) := by simpa using hh
  have hn := shape_nonpos lo_domain.1 hd ht hs hu
    (by norm_num [shapeC,loP,coLo,qVal]) hw
  cases i with
  | affine =>
    have he := shape_aff_nonpos lo_domain.1 hd ht hs hu
      (by norm_num [shapeC,loP,coLo,qVal]) hw
    have hp := loFrontAPos1 a b (k:=0) (by norm_num)
    have hu' := mul_pos (sq_pos_of_pos hd) hp
    rw [loFrontA_eq hd] at hu'
    exact ((not_lt.mpr he) hu').elim
  | common =>
    have hk : k ∈ Icc (0:ℝ) d := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    have e : k/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hk.1 hd.le,(div_le_one hd).mpr hk.2⟩
    rcases loCommonPos1 a b (k:=k/d) (by simpa using e) with hp|hb
    · rw [loFrontK_eq hd,mul_div_cancel₀ _ hd.ne'] at hp
      exact ((not_lt.mpr hn) hp).elim
    · exact ⟨rfl,hb⟩
  | mixed =>
    have hk : k ∈ Icc d 1 := by
      simp [closedChamber,closedSide,weakCode] at hu
      constructor <;> linarith
    rcases hd'.eq_or_lt with e|hd'
    · have hc : k = d := le_antisymm (hk.2.trans e.ge) hk.1
      have hp := loFrontMPos1 a b (k:=0) (by norm_num)
      rw [loFrontM_eq hd,mul_zero,add_zero] at hp
      rw [hc] at hn
      exact ((not_lt.mpr hn) hp).elim
    have e : (k-d)/(1-d) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr hd'.le),
        (div_le_one (sub_pos.mpr hd')).mpr (by linarith [hk.2])⟩
    have hp := loFrontMPos1 a b (k:=(k-d)/(1-d)) (by simpa using e)
    rw [loFrontM_eq hd,mul_div_cancel₀ _ (sub_pos.mpr hd').ne',show d+(k-d) = k by ring] at hp
    exact ((not_lt.mpr hn) hp).elim

#print axioms loP
#print axioms loQ
#print axioms lo_domain
#print axioms loBackA_eq
#print axioms loBackK_eq
#print axioms loBackM_eq
#print axioms loBack_order
#print axioms loFrontA_eq
#print axioms loFrontK_eq
#print axioms loFrontM_eq
#print axioms loFront_order

end
end MaisO51
