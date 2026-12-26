import MaisO51.HalfGlobal
import MaisO51.CaseIntegration

namespace MaisO51
noncomputable section
open Set

def tiePairA (i : WeakKind) (d h k : ℝ) :=
  chartA .common (3/5) (1/d) h + chartA i (3/5) d k

def tiePairB (i : WeakKind) (d h k : ℝ) :=
  chartB .common (3/5) (1/d) h + chartB i (3/5) d k

def tiePairGap (i : WeakKind) (d h k l : ℝ) :=
  4*(13/75)*(tiePairA i d h k + 2*l) - (tiePairB i d h k)^2

theorem tie_floor {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0) :
    33386/1000000 < tieValue a := by
  have hu : (792/1000:ℝ) ≠ a := by
    intro e
    rw [← e] at he
    norm_num [tieEquation] at he
  exact lt_trans (by norm_num [tieValue]) (tie_shape_max ha he (by norm_num) hu)

theorem tie_diagonal {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ tiePairGap .common 1 x x (tieValue a) := by
  have e : tiePairGap .common 1 x x (tieValue a) = 8*(13/75)*(tieValue a-tieValue x) := by
    norm_num [tiePairGap,tiePairA,tiePairB,tieValue,chartA,chartB,commonA,commonB,
      affineA,affineB,rowVariance,offset]
    ring
  rw [e]
  apply mul_nonneg (by norm_num)
  rcases eq_or_ne x a with rfl|hn
  · exact sub_nonneg.mpr le_rfl
  · exact sub_nonneg.mpr (tie_shape_max ha he hx hn).le

theorem tie_winner_gap {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0)
    {i : WeakKind} {d h k T : ℝ} (hd : 0 < d) (ht : 0 < T)
    (hw : Winner ⟨3/5,1,tieValue a⟩ (scalePoint (1/d) h k T))
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k)) :
    tiePairGap i d h k (tieValue a) ≤ 0 ∧ tiePairGap i d h k (33386/1000000) < 0 := by
  have hp : Admissible ⟨3/5,1,tieValue a⟩ :=
    ⟨⟨by norm_num,by norm_num,one_pos⟩,lt_trans (by norm_num) (tie_lower ha he)⟩
  obtain ⟨u,v⟩ := chart_values (S:=3/5) (by norm_num) (by norm_num) (one_div_pos.mpr hd).ne' hs
  obtain ⟨w,y⟩ := chart_values (S:=3/5) (by norm_num) (by norm_num) hd.ne' hu
  have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T)
    (sub_nonpos.mpr (winner_sublevel hp hw))
  rw [scale_identity hp (one_div_pos.mpr hd) ht] at hn
  simp only [one_div_one_div,u,v,w,y] at hn
  norm_num [axisValue,vVal,muVal,qVal,← one_div] at hn
  have hg : tiePairGap i d h k (tieValue a) ≤ 0 := by
    have hs' := sq_nonneg (2*(13/75)*T-tiePairB i d h k)
    unfold tiePairGap tiePairA tiePairB
    unfold tiePairB at hs'
    linarith only [hs',hn]
  refine ⟨hg,lt_of_lt_of_le ?_ hg⟩
  unfold tiePairGap
  linarith only [tie_floor ha he]

theorem equal_shape_reduction {p : Parameters} (hp : Admissible p) (hu' : dual p = p)
    (exclude : ∀ (i : WeakKind) (d h k T : ℝ), 0 < d → d < 1 → 0 < T →
      closedChamber (weakCode .common) (1/d) (-1) (1-h) →
      closedChamber (weakCode i) d (-1) (1-k) →
      ¬ Winner p (scalePoint (1/d) h k T)) :
    ∀ z, Representative p z → |z.w₁| = |z.w₂| := by
  have aux (z : Config) (hz : Representative p z) (ho : z.w₂^2 ≤ z.w₁^2) :
      |z.w₁| = |z.w₂| := by
    obtain ⟨i,r,h,k,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape hp hz ho
    rcases hr.eq_or_lt with he|he
    · rw [← he] at ha hb
      have eq : z.w₁^2 = z.w₂^2 := ha.trans (by simpa using hb.symm)
      simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt eq
    · have hd : 0 < r := by linarith
      have h' := exclude i (1/r) h k T (one_div_pos.mpr hd)
        ((div_lt_one hd).mpr he) ht
      rw [one_div_one_div] at h'
      exact (h' hs hu (by rw [hz']; exact hz.1)).elim
  intro z hz
  rcases le_total (z.w₂^2) (z.w₁^2) with h|h
  · exact aux z hz h
  · have hv := reverse_rep hp hz
    rw [hu'] at hv
    have he := aux _ hv (by simpa [reverseOrder,flipWeights,exchangeFeatures] using h)
    simpa [reverseOrder,flipWeights,exchangeFeatures] using he.symm

#print axioms tiePairA
#print axioms tiePairB
#print axioms tiePairGap
#print axioms tie_floor
#print axioms tie_diagonal
#print axioms tie_winner_gap
#print axioms equal_shape_reduction

end
end MaisO51
