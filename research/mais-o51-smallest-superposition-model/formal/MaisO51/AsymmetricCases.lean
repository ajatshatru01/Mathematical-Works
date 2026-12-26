import MaisO51.HalfReduction
import MaisO51.ReciprocalEvents

namespace MaisO51
noncomputable section
open Set

def symGap (S l m x : ℝ) :=
  2*(2*qVal S/3-m)*(chartA .common S 1 x + l) - (chartB .common S 1 x)^2

theorem sym_lower {S l m r h : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hm : 0 < 2*qVal S/3-m) (hr : 0 < r) (hh : h ∈ Ioo (0:ℝ) 1)
    (hg : 0 < symGap S l m (1-h)) : m < loss ⟨S,1,l⟩ (halfPoint r h) := by
  have hch : closedChamber (weakCode .common) 1 (-1) (1-(1-h)) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith [hh.1,hh.2]
  obtain ⟨u,v⟩ := chart_values hp.1.1 hp.1.2.1 one_ne_zero hch
  have e := scale_identity hp one_pos (one_div_pos.mpr hr) (1-h) (1-h) m
  have he : scalePoint 1 (1-h) (1-h) (1/r) = halfPoint r h := by
    have hs := Real.sqrt_pos.mpr hr
    have eq : r / Real.sqrt r = Real.sqrt r := (div_eq_iff hs.ne').mpr
      (by rw [← sq,Real.sq_sqrt hr.le])
    simp [scalePoint,chartMap,halfPoint,neg_div,eq,mul_comm]
  rw [he] at e
  simp only [div_one,u,v] at e
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sq_nonneg (1/r))
  rw [e]
  apply pos_of_mul_pos_right _ hm.le
  unfold symGap at hg
  linarith only [hg,sq_nonneg ((2*qVal S/3-m)*(1/r)-chartB .common S 1 (1-h))]

set_option maxHeartbeats 1200000 in
theorem fifth_gap (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) :
    0 < symGap (1/5) (1/200) (1066/10000) x := by
  have h0 := h.1
  have h1 := sub_nonneg.mpr h.2
  let t := x - 21/100
  have eq : symGap (1/5) (1/200) (1066/10000) x =
      218843995014043528111992091/85830688476562500000000000000 + (t + (-3333450620949/9765625000000))^2/100 +
      t^2 * (19592129629051/117187500000000 * x^0 * (1-x)^6 +
        158970666431159/175781250000000 * x^1 * (1-x)^5 +
        133329721390859/70312500000000 * x^2 * (1-x)^4 +
        11544530548951/5859375000000 * x^3 * (1-x)^3 +
        75151810480259/70312500000000 * x^4 * (1-x)^2 +
        51314351409959/175781250000000 * x^5 * (1-x)^1 +
        11057820376553/351562500000000 * x^6 * (1-x)^0) := by
    norm_num [symGap,chartA,chartB,commonA,commonB,affineA,affineB,
      offset,rowVariance,qVal,t]
    ring
  rw [eq]
  positivity

set_option maxHeartbeats 1200000 in
theorem third_gap (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) :
    0 < symGap (1/3) (3987/1000000) (10949195/100000000) x := by
  have h0 := h.1
  have h1 := sub_nonneg.mpr h.2
  let t := x - 11931/25000
  have eq : symGap (1/3) (3987/1000000) (10949195/100000000) x =
      344390007153595897817060824813724531498991228381331151/16973353922367095947265625000000000000000000000000000000000000 + (t + (-33438751989992478986140793/411987304687500000000000000000))^2/100 +
      t^2 * (2521596399133869244476694937/19775390625000000000000000000 * x^0 * (1-x)^6 +
        19650557556359443432073979433/29663085937500000000000000000 * x^1 * (1-x)^5 +
        16086149810994118846982704433/11865234375000000000000000000 * x^2 * (1-x)^4 +
        4145096698840980023338809811/2966308593750000000000000000 * x^3 * (1-x)^3 +
        9121003156406872726175154433/11865234375000000000000000000 * x^4 * (1-x)^2 +
        2172118282176252480152959811/9887695312500000000000000000 * x^5 * (1-x)^1 +
        4661473619568309837867604433/177978515625000000000000000000 * x^6 * (1-x)^0) := by
    norm_num [symGap,chartA,chartB,commonA,commonB,affineA,affineB,
      offset,rowVariance,qVal,t]
    ring
  rw [eq]
  positivity

theorem strict_asymmetry {S l m : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hm : 0 < 2*qVal S/3-m) (ha : m ≤ axisValue S 1)
    (ht : ∃ z, loss ⟨S,1,l⟩ z < m) (hg : ∀ x ∈ Icc (0:ℝ) 1, 0 < symGap S l m x) :
    (∀ z, Winner ⟨S,1,l⟩ z → ¬ Axis z ∧ |z.w₁| ≠ |z.w₂|) ∧
    NonaxisTie ⟨S,1,l⟩ := by
  obtain ⟨w,hw⟩ := ht
  have H (z : Config) (hz : Winner ⟨S,1,l⟩ z) : ¬ Axis z ∧ |z.w₁| ≠ |z.w₂| := by
    have hu := (hz w).trans_lt hw
    have hn : ¬ Axis z := fun he => (not_lt.mpr (axis_lower hp z he)) (hu.trans_le ha)
    refine ⟨hn,fun he => ?_⟩
    obtain ⟨y,⟨hy,ho⟩,_⟩ := unique_representative hz hn
    have he' : |y.w₁| = |y.w₂| := by
      rcases ho with rfl|rfl <;> simpa [flipWeights] using he
    obtain ⟨r,h,hr,hh,rfl⟩ := symmetric_representative hp hy he'
    have lo := sym_lower hp hm hr hh (hg (1-h) ⟨by linarith [hh.2],by linarith [hh.1]⟩)
    exact (not_lt.mpr (hy.1 w)) (hw.trans lo)
  refine ⟨H,?_⟩
  obtain ⟨z,hz⟩ := winner_exists hp
  obtain ⟨x,⟨hx,_⟩,_⟩ := unique_representative hz (H z hz).1
  obtain ⟨hs,he⟩ := swap_winner_distinct hp rfl hx.1 (H x hx.1).2
  obtain ⟨y,⟨hy,ho⟩,_⟩ := unique_representative hs (H _ hs).1
  exact ⟨x,y,hx,hy,fun e => he (by rw [← e] at ho; exact ho)⟩

theorem fifth_asymmetric :
    (∀ z, Winner ⟨1/5,1,1/200⟩ z → ¬ Axis z ∧ |z.w₁| ≠ |z.w₂|) ∧
    NonaxisTie ⟨1/5,1,1/200⟩ := by
  refine strict_asymmetry ?_ ?_ ?_ fixed_fifth fifth_gap
  all_goals norm_num [Admissible,RayDomain,axisValue,vVal,muVal,qVal]

theorem third_asymmetric :
    (∀ z, Winner ⟨1/3,1,3987/1000000⟩ z → ¬ Axis z ∧ |z.w₁| ≠ |z.w₂|) ∧
    NonaxisTie ⟨1/3,1,3987/1000000⟩ := by
  refine strict_asymmetry ?_ ?_ ?_ fixed_third third_gap
  all_goals norm_num [Admissible,RayDomain,axisValue,vVal,muVal,qVal]

def symmetricReps (p : Parameters) :=
  {z | Representative p z ∧ |z.w₁| = |z.w₂|}

def strongReps (p : Parameters) :=
  {z | Representative p z ∧ |z.w₂| < |z.w₁|}

open scoped Classical

theorem equal_count {p : Parameters} (hp : Admissible p) (hi : p.I = 1) :
    (winners p).ncard = 2*(symmetricReps p).ncard + 4*(strongReps p).ncard +
      (if MinimumAt p (axisValue p.S 1) then 4 else 0) := by
  have hd : dual p = p := by cases p; simp_all [dual]
  have rev {z} (hz : Representative p z) : Representative p (reverseOrder z) := by
    have e := reverse_rep hp hz
    rwa [hd] at e
  let L := reverseOrder '' strongReps p
  have mem {z} : z ∈ L ↔ Representative p z ∧ |z.w₁| < |z.w₂| := by
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨rev hy.1,by simpa [reverseOrder,flipWeights,exchangeFeatures] using hy.2⟩
    · rintro ⟨hy,he⟩
      exact ⟨_,⟨rev hy,by simpa [reverseOrder,flipWeights,exchangeFeatures] using he⟩,reverse_twice z⟩
  have eq : representatives p = symmetricReps p ∪ (strongReps p ∪ L) := by
    ext z
    simp only [mem_union,mem,symmetricReps,strongReps,representatives,mem_setOf_eq]
    constructor
    · intro h
      rcases lt_trichotomy |z.w₁| |z.w₂| with e|e|e
      · exact Or.inr (Or.inr ⟨h,e⟩)
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr (Or.inl ⟨h,e⟩)
    · rintro (h|h|h) <;> exact h.1
  have d : Disjoint (symmetricReps p) (strongReps p ∪ L) := by
    rw [Set.disjoint_left]
    rintro z hz (h|h)
    · exact h.2.ne hz.2.symm
    · exact (mem.mp h).2.ne hz.2
  have d' : Disjoint (strongReps p) L := Set.disjoint_left.mpr
    fun _ h h' => lt_asymm h.2 (mem.mp h').2
  have hf := (winning_finiteness hp).1
  have fs : (strongReps p).Finite := hf.subset (fun _ h => h.1)
  have fl : L.Finite := fs.image _
  have fe : (symmetricReps p).Finite := hf.subset (fun _ h => h.1)
  have hc : L.ncard = (strongReps p).ncard :=
    ncard_image_of_injOn (Function.LeftInverse.injective reverse_twice).injOn
  rw [physical_count hp,eq,ncard_union_eq d fe (fs.union fl),ncard_union_eq d' fs fl,hc]
  unfold AxisCount
  rw [hi,if_pos (show (1:ℝ) = 1 from rfl)]
  split <;> omega

theorem asym_four {S l : ℝ} (hp : Admissible ⟨S,1,l⟩)
    (hh : ∀ z, Winner ⟨S,1,l⟩ z → ¬ Axis z ∧ |z.w₁| ≠ |z.w₂|) :
    4 ≤ (winners ⟨S,1,l⟩).ncard ∧ 4 ∣ (winners ⟨S,1,l⟩).ncard := by
  have he : symmetricReps ⟨S,1,l⟩ = ∅ := Set.eq_empty_iff_forall_not_mem.mpr
    fun z h => (hh z h.1.1).2 h.2
  obtain ⟨x,hx⟩ := winner_exists hp
  have hpos := (ncard_pos (winning_finiteness hp).2).mpr ⟨x,hx⟩
  have e := equal_count hp rfl
  rw [he,ncard_empty] at e
  split at e <;> omega

theorem fifth_four : 4 ≤ (winners ⟨1/5,1,1/200⟩).ncard ∧
    4 ∣ (winners ⟨1/5,1,1/200⟩).ncard :=
  asym_four (by norm_num [Admissible,RayDomain]) fifth_asymmetric.1

theorem third_four : 4 ≤ (winners ⟨1/3,1,3987/1000000⟩).ncard ∧
    4 ∣ (winners ⟨1/3,1,3987/1000000⟩).ncard :=
  asym_four (by norm_num [Admissible,RayDomain]) third_asymmetric.1

#print axioms symGap
#print axioms sym_lower
#print axioms fifth_gap
#print axioms third_gap
#print axioms strict_asymmetry
#print axioms fifth_asymmetric
#print axioms third_asymmetric
#print axioms symmetricReps
#print axioms strongReps
#print axioms equal_count
#print axioms asym_four
#print axioms fifth_four
#print axioms third_four

end
end MaisO51
