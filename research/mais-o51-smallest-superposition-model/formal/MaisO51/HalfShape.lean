import MaisO51.HalfReduction

namespace MaisO51
noncomputable section
open Set


theorem ordered_shape {p : Parameters} (hp : Admissible p)
    {z : Config} (hz : Representative p z) (ho : z.w₂^2 ≤ z.w₁^2) :
    ∃ i r h k T, 1 ≤ r ∧ 0 < T ∧ scalePoint r h k T = z ∧
      closedChamber (weakCode .common) r (-1) (1-h) ∧
      closedChamber (weakCode i) (1/r) (-1) (1-k) ∧
      z.w₁^2 = r/T ∧ z.w₂^2 = (1/r)/T := by
  obtain ⟨r,T,h,k,hr,ht,rfl⟩ := winner_scale_coordinates hp hz
  let y : SignedPoint := ⟨-1,r/T,1/T,(1-h)/T,(1-k)/T⟩
  have hv : ChartValid y := ⟨Or.inl rfl,div_pos hr ht,one_div_pos.mpr ht⟩
  have ha : (scalePoint r h k T).w₁^2 = r/T := (chart_signals y hv).1
  have hb : (scalePoint r h k T).w₂^2 = (1/r)/T := by
    refine (chart_signals y hv).2.trans ?_
    dsimp [y]
    field_simp
    ring
  have he : -((scalePoint r h k T).w₁*(scalePoint r h k T).w₂) = 1/T := by
    unfold scalePoint
    rw [chart_cross y hv]
    simp [y]
  obtain ⟨⟨j,i⟩,⟨_,hch⟩,_⟩ := canonical_chart hp hz.1 hz.2.1
  cases j
  · simp only [InOrderedChart,Bool.false_eq_true,if_false] at hch
    have rows := hch.2
    rw [ha,hb,he] at rows
    obtain ⟨_,_,_,_,_,_,_,ca,cb,_⟩ := rows
    have aux (a b : ℝ) (l : WeakKind)
        (e : rowCode (a/T) (1/T) ((1-b)/T) = weakCode l) :
        closedChamber (weakCode l) a (-1) (1-b) := by
      have hh := normalized_code (a := a/T) (b := (1-b)/T) (one_div_pos.mpr ht)
      rwa [e,show a/T/(1/T) = a by field_simp,
        show (1-b)/T/(1/T) = 1-b by field_simp,sub_sub_cancel] at hh
    have hu : 1 ≤ r := by
      rw [ha,hb,div_le_div_iff_of_pos_right ht] at ho
      by_contra! hn
      have e := (div_le_iff₀ hr).mp ho
      nlinarith
    refine ⟨i,r,h,k,T,hu,ht,rfl,?_,?_,ha,hb⟩
    · exact aux r h _ ca
    · exact aux (1/r) k _ cb
  · exact False.elim ((not_lt_of_ge ho) hch.1)


def pairA (i : WeakKind) (d h k : ℝ) :=
  chartA .common (1/2) (1/d) h + chartA i (1/2) d k + 1/50

def pairB (i : WeakKind) (d h k : ℝ) :=
  chartB .common (1/2) (1/d) h + chartB i (1/2) d k

def pairGap (i : WeakKind) (d h k C : ℝ) :=
  4*C*pairA i d h k - (pairB i d h k)^2

theorem pair_stationary {i : WeakKind} {d h k T : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hw : Winner halfParams (scalePoint (1/d) h k T))
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k)) :
    let C := 1/3-loss halfParams (scalePoint (1/d) h k T)
    pairA i d h k = C*T^2 ∧ pairB i d h k = 2*C*T := by
  obtain ⟨a,b⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) (one_div_pos.mpr hd).ne' hs
  obtain ⟨u,v⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) hd.ne' hu
  have e := scale_stationary half_admissible (one_div_pos.mpr hd) ht h k hw
  dsimp only [halfParams] at e
  rw [one_div_one_div,a,b,u,v] at e
  norm_num [pairA,pairB,qVal,halfParams] at e ⊢
  constructor <;> linarith

theorem winner_gap {i : WeakKind} {d h k T : ℝ}
    (hd : 0 < d) (ht : 0 < T)
    (hw : Winner halfParams (scalePoint (1/d) h k T))
    (hs : closedChamber (weakCode .common) (1/d) (-1) (1-h))
    (hu : closedChamber (weakCode i) d (-1) (1-k)) :
    pairGap i d h k (727/3000) < 0 := by
  obtain ⟨a,b⟩ := pair_stationary hd ht hw hs hu
  let C := 1/3-loss halfParams (scalePoint (1/d) h k T)
  have hc : 727/3000 < C := by unfold C; linarith [(half_winner_below hw).1]
  rw [pairGap,a,b]
  change 4*(727/3000)*(C*T^2)-(2*C*T)^2 < 0
  have hp : 0 < C := lt_trans (by norm_num) hc
  linarith only [mul_pos (mul_pos hp (sq_pos_of_pos ht)) (sub_pos.mpr hc)]

theorem half_coefficient {z : Config} (hw : Winner halfParams z) :
    727/3000 < 1/3-loss halfParams z ∧ 1/3-loss halfParams z ≤ 1/3 := by
  constructor
  · linarith [(half_winner_below hw).1]
  · apply sub_le_self
    rw [loss_scalar _ half_admissible.1.1 half_admissible.1.2.1]
    exact add_nonneg (add_nonneg (scalar_nonneg _ _ _ _)
      (mul_nonneg half_admissible.1.2.2.le (scalar_nonneg _ _ _ _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) half_admissible.2.le)
        (sq_nonneg _)) (sq_nonneg _))

theorem half_diagonal {z : Config} (hw : Winner halfParams z) {x : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ pairGap .common 1 x x (1/3-loss halfParams z) := by
  let m := loss halfParams z
  let C := 1/3-m
  let B := chartB .common (1/2) 1 x
  let A := chartA .common (1/2) 1 x
  have hc : 0 < C := lt_trans (by norm_num) (half_coefficient hw).1
  have hb : 0 < B := by
    norm_num [B,chartB,commonB,affineB,rowVariance,offset]
    linarith [hx.2,pow_nonneg hx.1 4]
  let T := B/C
  have ht : 0 < T := div_pos hb hc
  have hi : closedChamber (weakCode .common) 1 (-1) (1-x) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith [hx.1,hx.2]
  obtain ⟨hu,hv⟩ := chart_values (S:=1/2) (by norm_num) (by norm_num) one_ne_zero hi
  have e := scale_identity half_admissible one_pos ht x x m
  have h := mul_nonneg (sq_nonneg T) (sub_nonneg.mpr (hw (scalePoint 1 x x T)))
  change 0 ≤ T^2*(loss halfParams (scalePoint 1 x x T)-m) at h
  rw [e] at h
  have hh : 0 ≤ C*T^2-T*(B+B)+(A+A)+1/50 := by
    norm_num [halfParams,qVal,hu,hv] at h
    unfold C A B
    linarith only [h]
  have he : C*T = B := mul_div_cancel₀ _ hc.ne'
  have hp := mul_nonneg hc.le hh
  have hu' : 0 ≤ 4*C*(A+A+1/50)-(B+B)^2 := by
    rw [← he] at hp ⊢
    linarith only [hp]
  simpa only [pairGap,pairA,pairB,div_one] using hu'

theorem half_shape_reduction
    (exclude : ∀ (i : WeakKind) (d h k T : ℝ), 0 < d → d < 1 → 0 < T →
      closedChamber (weakCode .common) (1/d) (-1) (1-h) →
      closedChamber (weakCode i) d (-1) (1-k) →
      ¬ Winner halfParams (scalePoint (1/d) h k T)) :
    ∀ z, Representative halfParams z → |z.w₁| = |z.w₂| := by
  have aux (z : Config) (hz : Representative halfParams z) (ho : z.w₂^2 ≤ z.w₁^2) :
      |z.w₁| = |z.w₂| := by
    obtain ⟨i,r,h,k,T,hr,ht,hz',hs,hu,ha,hb⟩ := ordered_shape half_admissible hz ho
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
  · have hv := reverse_rep half_admissible hz
    rw [show dual halfParams = halfParams by norm_num [dual,halfParams]] at hv
    have he := aux _ hv (by simpa [reverseOrder,flipWeights,exchangeFeatures] using h)
    simpa [reverseOrder,flipWeights,exchangeFeatures] using he.symm

#print axioms ordered_shape
#print axioms pairA
#print axioms pairB
#print axioms pairGap
#print axioms pair_stationary
#print axioms winner_gap
#print axioms half_coefficient
#print axioms half_diagonal
#print axioms half_shape_reduction

end
end MaisO51
