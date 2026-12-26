import MaisO51.LiftCount

namespace MaisO51
noncomputable section
open Set

def countedRows (z : Config) (i : WeakKind) : Prop :=
  rowCode (z.w₁^2) (-(z.w₁*z.w₂)) z.b₁ = weakCode .common ∧
  rowCode (z.w₂^2) (-(z.w₁*z.w₂)) z.b₂ = weakCode i

def countSet (p : Parameters) (m : ℝ) : WeakKind → Set Config
  | .common => encodePoint '' commonPhysical p m
  | .mixed => encodePoint '' mixedPhysical p m
  | .affine => (fun z : AffinePoint => scalePoint z.1.re⁻¹ z.2.2.re
      (1-(1-p.S)*(z.2.1.re+1-z.1.re)/2) z.2.1.re) '' affinePhysical p m

theorem counted_rows_mem {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m)
    {z : Config} (hz : Representative p z) {i : WeakKind} (rows : countedRows z i) :
    z ∈ countSet p m i := by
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
  unfold countedRows at rows
  rw [ha,hb,he] at rows
  have aux (a b : ℝ) (l : WeakKind)
      (e : rowCode (a/T) (1/T) ((1-b)/T) = weakCode l) :
      closedChamber (weakCode l) a (-1) (1-b) := by
    have hh := normalized_code (a := a/T) (b := (1-b)/T) (one_div_pos.mpr ht)
    rwa [e,show a/T/(1/T) = a by field_simp,
      show (1-b)/T/(1/T) = 1-b by field_simp,sub_sub_cancel] at hh
  have hk := aux (1/r) k _ rows.2
  have e := chart_level hp hr ht hz.1 (aux r h .common rows.1) hk
  rw [(winner_at_value hm).mp hz.1] at e
  let a : LevelPoint := (r,T,h,k)
  have hl : a ∈ levelLocus p m i := ⟨Complex.ofReal_ne_zero.mpr hr.ne',chart_level_complex e⟩
  have hn : a.2.1 ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  cases i with
  | common => exact ⟨a,⟨hl,hn⟩,by simp [a,encodePoint]⟩
  | mixed =>
    have u : 1-k+1/r+ -1 ≤ 0 := hk.2.2.2
    have v : 0 < 1/r := one_div_pos.mpr hr
    have hpos : 0 < k := by linarith
    exact ⟨a,⟨hl,hn,Complex.ofReal_ne_zero.mpr hpos.ne'⟩,by simp [a,encodePoint]⟩
  | affine =>
    have hmem : dropAffine a ∈ affineLocus p m := by
      rw [affine_image]
      exact ⟨a,hl,rfl⟩
    have ek := e.2.1
    dsimp [chartE] at ek
    have hke : 1-(1-p.S)*(T+1-r⁻¹)/2 = k := by
      rw [one_div] at ek
      linear_combination ek/2
    refine ⟨dropAffine a,⟨hmem,hn⟩,?_⟩
    simp [a,dropAffine,← Complex.ofReal_inv,hke]

def otherSet (p : Parameters) (m : ℝ) :=
  countSet p m .mixed ∪ countSet p m .affine

theorem count_cover {p : Parameters} (hp : Admissible p) {m n : ℝ} (hm : MinimumAt p m)
    (hn : MinimumAt (dual p) n) :
    representatives p ⊆ countSet p m .common ∪
      (otherSet p m ∪ reverseOrder '' otherSet (dual p) n) := by
  intro z hz
  obtain ⟨⟨j,i⟩,⟨_,hch⟩,_⟩ := canonical_chart hp hz.1 hz.2.1
  cases j
  · simp only [InOrderedChart,Bool.false_eq_true,if_false] at hch
    obtain ⟨_,_,_,_,_,_,_,ca,cb,_⟩ := hch.2
    have h := counted_rows_mem hp hm hz (i := i) ⟨ca,cb⟩
    cases i with
    | common => exact Or.inl h
    | mixed => exact Or.inr (Or.inl (Or.inl h))
    | affine => exact Or.inr (Or.inl (Or.inr h))
  · simp only [InOrderedChart,if_true] at hch
    obtain ⟨_,_,_,_,_,_,_,ca,cb,_⟩ := hch.2
    have h : countedRows (reverseOrder z) i := by
      simpa [countedRows,reverseOrder,flipWeights,exchangeFeatures,mul_comm] using And.intro ca cb
    have u := counted_rows_mem (dual_admissible hp) hn (reverse_rep hp hz) h
    cases i with
    | common => exact Or.inl (counted_rows_mem hp hm hz ⟨cb,ca⟩)
    | mixed => exact Or.inr (Or.inr ⟨reverseOrder z,Or.inl u,reverse_twice z⟩)
    | affine => exact Or.inr (Or.inr ⟨reverseOrder z,Or.inr u,reverse_twice z⟩)

theorem other_card {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    (otherSet p m).Finite ∧ (otherSet p m).ncard ≤ 170 := by
  have u : (mixedPhysical p m).Finite := (full_level_finite hp hm .mixed).subset fun _ h => h.1
  have v : (affinePhysical p m).Finite := (affine_level_finite hp hm).subset fun _ h => h.1
  refine ⟨(u.image _).union (v.image _), (ncard_union_le _ _).trans ?_⟩
  exact Nat.add_le_add ((ncard_image_le u).trans (mixed_card hp hm))
    ((ncard_image_le v).trans (affine_card hp hm))

theorem representatives_bound {p : Parameters} (hp : Admissible p) :
    (representatives p).ncard ≤ 640 := by
  obtain ⟨m,hm,_⟩ := minimum_value_unique hp
  obtain ⟨n,hn,_⟩ := minimum_value_unique (dual_admissible hp)
  have hf : (commonPhysical p m).Finite := (full_level_finite hp hm .common).subset fun _ h => h.1
  obtain ⟨hu,u⟩ := other_card hp hm
  obtain ⟨hv,v⟩ := other_card (dual_admissible hp) hn
  apply (ncard_le_ncard (count_cover hp hm hn)
    ((hf.image encodePoint).union (hu.union (hv.image reverseOrder)))).trans
  apply (ncard_union_le _ _).trans
  exact Nat.add_le_add ((ncard_image_le hf).trans (common_card hp hm))
    ((ncard_union_le _ _).trans (Nat.add_le_add u ((ncard_image_le hv).trans v)))

theorem winners_bound {p : Parameters} (hp : Admissible p) :
    (winners p).ncard ≤ 1284 := by
  rw [physical_count hp]
  have := representatives_bound hp
  have := axis_count_le_two p
  omega

#print axioms countedRows
#print axioms countSet
#print axioms counted_rows_mem
#print axioms otherSet
#print axioms count_cover
#print axioms other_card
#print axioms representatives_bound
#print axioms winners_bound

end
end MaisO51
