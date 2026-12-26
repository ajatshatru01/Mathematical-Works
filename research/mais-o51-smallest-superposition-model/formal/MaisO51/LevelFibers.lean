import MaisO51.ChartMoments

namespace MaisO51
noncomputable section

open Set

abbrev LevelPoint := ℂ × ℂ × ℂ × ℂ

def levelLocus (p : Parameters) (m : ℝ) (i : WeakKind) : Set LevelPoint :=
  {z | z.1 ≠ 0 ∧ StationaryLevel i (p.S : ℂ) p.I p.lam m z.1 z.2.2.1 z.2.2.2 z.2.1}

def positiveRatio (r : ℂ) := ∃ a : ℝ, 0 < a ∧ r = a

def scaleSet (Z : Set LevelPoint) (r : ℂ) : Set ℂ :=
  {t | ∃ h k, (r,t,h,k) ∈ Z}

def encodePoint (z : LevelPoint) : Config :=
  scalePoint z.1.re z.2.2.1.re z.2.2.2.re z.2.1.re

variable {p : Parameters} {m : ℝ} {i : WeakKind}

theorem chart_bias_finite (hp : Admissible p) (i : WeakKind) (x T : ℂ) :
    {h : ℂ | chartE i (p.S : ℂ) x h T = 0}.Finite := by
  have hs : (p.S : ℂ) ≠ 0 := by exact_mod_cast hp.1.1.ne'
  have ht : (p.S : ℂ) ≠ 1 := by exact_mod_cast hp.1.2.1.ne
  cases i with
  | common => exact common_fiber hs ht x T
  | mixed =>
    let q := 1-(p.S : ℂ)
    apply (mixed_fiber ht (T*q^2-q^2*x-2) (q^2*x^2/3+q*x-q+2-2*T*q^2*x/3-T*q)).subset
    intro h hh
    simp only [mem_setOf_eq,chartE,q] at *
    linear_combination hh
  | affine =>
    apply (finite_singleton (((1-(p.S : ℂ))*(x-T)+1+p.S)/2)).subset
    intro h hh
    simp only [mem_setOf_eq,chartE,mem_singleton_iff] at *
    linear_combination -hh/2

theorem finite_scale_slice (hp : Admissible p) (r T : ℂ) :
    {z ∈ levelLocus p m i | z.1 = r ∧ z.2.1 = T}.Finite := by
  have f := (chart_bias_finite hp .common r T).prod (chart_bias_finite hp i (1/r) T)
  apply (f.image (fun y => (r,T,y.1,y.2))).subset
  rintro ⟨a,t,h,k⟩ ⟨hz,ha,ht⟩
  change a = r at ha
  change t = T at ht
  subst a t
  exact ⟨(h,k),⟨hz.2.1,hz.2.2.1⟩,rfl⟩

theorem finite_ratio_slice (hp : Admissible p) (r : ℂ)
    (hf : (scaleSet (levelLocus p m i) r).Finite) :
    {z ∈ levelLocus p m i | z.1 = r}.Finite := by
  apply (hf.biUnion (fun T _ => finite_scale_slice (i := i) (m := m) hp r T)).subset
  rintro ⟨a,t,h,k⟩ ⟨hz,ha⟩
  change a = r at ha
  subst a
  simp only [mem_iUnion]
  exact ⟨t,⟨h,k,hz⟩,hz,rfl,rfl⟩

def FiniteProjections (p : Parameters) (m : ℝ) (i : WeakKind) : Prop :=
  (Prod.fst '' levelLocus p m i).Finite ∧
  ∀ r, positiveRatio r → (scaleSet (levelLocus p m i) r).Finite

theorem isolated_level (hp : Admissible p) (hf : FiniteProjections p m i)
    {z : LevelPoint} (hz : z ∈ levelLocus p m i) (hr : positiveRatio z.1) :
    ∃ U : Set LevelPoint, IsOpen U ∧ z ∈ U ∧ U ∩ levelLocus p m i = {z} :=
  isolated_over_ratio _ Prod.fst continuous_fst z hz hz.1 hf.1.diff
    (finite_ratio_slice hp _ (hf.2 _ hr))

def physicalImage (p : Parameters) (m : ℝ) (i : WeakKind) :=
  encodePoint '' {z ∈ levelLocus p m i | positiveRatio z.1}

theorem finite_image_level (hp : Admissible p) (hf : FiniteProjections p m i) :
    (physicalImage p m i).Finite := by
  apply Set.Finite.image
  have f := hf.1.sep positiveRatio
  apply (f.biUnion (fun r hr => finite_ratio_slice hp r (hf.2 r hr.2))).subset
  rintro z ⟨hz,h⟩
  simp only [mem_iUnion]
  exact ⟨z.1,⟨⟨z,hz,rfl⟩,h⟩,hz,rfl⟩

def orderedReps (p : Parameters) : Set Config :=
  {z | Representative p z ∧ z.w₂^2 ≤ z.w₁^2}

theorem finite_ordered (hp : Admissible p) (hm : MinimumAt p m)
    (hf : ∀ i, FiniteProjections p m i) : (orderedReps p).Finite := by
  have b (i : WeakKind) := finite_image_level hp (hf i)
  apply ((b .common).union ((b .mixed).union (b .affine))).subset
  rintro z ⟨hz,ho⟩
  obtain ⟨i,r,h,k,T,hr,_,he,e⟩ := ordered_level hp hz ho
  rw [(winner_at_value hm).mp hz.1] at e
  have hmem : z ∈ physicalImage p m i := by
    refine ⟨(r,T,h,k),⟨⟨Complex.ofReal_ne_zero.mpr hr.ne',chart_level_complex e⟩,r,hr,rfl⟩,?_⟩
    simpa [encodePoint] using he
  cases i with
  | common => exact Or.inl hmem
  | mixed => exact Or.inr (Or.inl hmem)
  | affine => exact Or.inr (Or.inr hmem)

theorem finite_from_projections
    (h : ∀ p, Admissible p → ∀ m, MinimumAt p m → ∀ i, FiniteProjections p m i)
    (hp : Admissible p) : (representatives p).Finite ∧ (winners p).Finite := by
  have f (a : Parameters) (ha : Admissible a) : (orderedReps a).Finite := by
    obtain ⟨u,hu,_⟩ := minimum_value_unique ha
    exact finite_ordered ha hu (h a ha u hu)
  suffices g : (representatives p).Finite from ⟨g,(winner_finite_iff hp).mpr g⟩
  apply ((f p hp).union ((f _ (dual_admissible hp)).image reverseOrder)).subset
  intro z hz
  rcases le_total (z.w₂^2) (z.w₁^2) with ho | ho
  · exact Or.inl ⟨hz,ho⟩
  · refine Or.inr ⟨reverseOrder z,⟨reverse_rep hp hz,?_⟩,reverse_twice z⟩
    simpa [reverseOrder,flipWeights,exchangeFeatures] using ho

#print axioms LevelPoint
#print axioms levelLocus
#print axioms positiveRatio
#print axioms scaleSet
#print axioms encodePoint
#print axioms chart_bias_finite
#print axioms finite_scale_slice
#print axioms finite_ratio_slice
#print axioms FiniteProjections
#print axioms isolated_level
#print axioms physicalImage
#print axioms finite_image_level
#print axioms orderedReps
#print axioms finite_ordered
#print axioms finite_from_projections

end
end MaisO51
