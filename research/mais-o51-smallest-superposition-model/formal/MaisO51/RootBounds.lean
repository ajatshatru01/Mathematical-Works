import MaisO51.Targets
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Rational row tests, strict self-mapping and certified local uniqueness. -/
namespace MaisO51
open Set Metric NNReal

abbrev RootSpace (n : ℕ) := Fin n → ℝ

structure RootData (n : ℕ) where
  center : Fin n → ℚ
  radius : Fin n → ℚ
  err : Fin n → ℚ
  bound : Fin n → Fin n → ℚ
  rate : ℚ

variable {n : ℕ} {d : RootData n}

def rootCheck (d : RootData n) : Bool :=
  decide (0 ≤ d.rate ∧ d.rate < 1 ∧ ∀ i, 0 < d.radius i ∧ 0 ≤ d.err i ∧
    (∀ j, 0 ≤ d.bound i j) ∧ (∑ j, d.bound i j) ≤ d.rate ∧
    d.err i + (∑ j, d.bound i j * d.radius j) < d.radius i)

noncomputable section

def centerVec (d : RootData n) : RootSpace n := fun i => d.center i

def radiusVec (d : RootData n) : RootSpace n := fun i => d.radius i

def rootBox (d : RootData n) : Set (RootSpace n) :=
  Icc (centerVec d - radiusVec d) (centerVec d + radiusVec d)

theorem in_root_box {x : RootSpace n} :
    x ∈ rootBox d ↔ ∀ i, |x i - centerVec d i| ≤ radiusVec d i := by
  constructor
  · rintro ⟨l,h⟩ i
    rw [abs_le]
    have lo : centerVec d i - radiusVec d i ≤ x i := l i
    have hi : x i ≤ centerVec d i + radiusVec d i := h i
    constructor <;> linarith
  · intro h
    constructor <;> intro i <;> specialize h i <;> rw [abs_le] at h
    · change centerVec d i - radiusVec d i ≤ x i
      linarith
    · change x i ≤ centerVec d i + radiusVec d i
      linarith

theorem row_check (ok : rootCheck d = true) :
    0 ≤ (d.rate : ℝ) ∧ (d.rate : ℝ) < 1 ∧ ∀ i, 0 < radiusVec d i ∧ 0 ≤ (d.err i : ℝ) ∧
    (∀ j, 0 ≤ (d.bound i j : ℝ)) ∧ (∑ j, (d.bound i j : ℝ)) ≤ (d.rate : ℝ) ∧
    (d.err i : ℝ) + (∑ j, (d.bound i j : ℝ) * radiusVec d j) < radiusVec d i := by
  rw [rootCheck,decide_eq_true_eq] at ok
  unfold radiusVec
  exact_mod_cast ok

theorem center_mem (ok : rootCheck d = true) : centerVec d ∈ rootBox d := by
  rw [in_root_box]
  intro i
  rw [sub_self,abs_zero]
  exact ((row_check ok).2.2 i).1.le

variable {G F : RootSpace n → RootSpace n}

def RowBounds (d : RootData n) (G : RootSpace n → RootSpace n) : Prop :=
  ∀ i, ∃ L : RootSpace n → RootSpace n →L[ℝ] ℝ, ∀ x ∈ rootBox d,
    HasFDerivAt (fun y => G y i) (L x) x ∧
    ∀ j, |L x (Pi.single j 1)| ≤ (d.bound i j : ℝ)

def CenterBounds (d : RootData n) (G : RootSpace n → RootSpace n) : Prop :=
  ∀ i, |G (centerVec d) i - centerVec d i| ≤ (d.err i : ℝ)

theorem linear_row (L : RootSpace n →L[ℝ] ℝ) (v : RootSpace n) (M : Fin n → ℝ)
    (h : ∀ j, |L (Pi.single j 1)| ≤ M j) :
    |L v| ≤ ∑ j, M j * |v j| := by
  have he : v = ∑ j, v j • (Pi.single j 1 : RootSpace n) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

theorem row_difference (h : RowBounds d G) {x y : RootSpace n}
    (hx : x ∈ rootBox d) (hy : y ∈ rootBox d) (i : Fin n) :
    |G x i - G y i| ≤ ∑ j, (d.bound i j : ℝ) * |x j - y j| := by
  obtain ⟨L,hl⟩ := h i
  have hc : Convex ℝ (rootBox d) := convex_Icc _ _
  obtain ⟨z,hz,e⟩ := domain_mvt (f := fun u => G u i) (f' := L)
    (fun u hu => (hl u hu).1.hasFDerivWithinAt) hc hy hx
  rw [e]
  exact linear_row (L z) (x-y) _ (hl z (hc.segment_subset hy hx hz)).2

theorem strict_image (ok : rootCheck d = true) (h : RowBounds d G) (hc : CenterBounds d G)
    {x : RootSpace n} (hx : x ∈ rootBox d) (i : Fin n) :
    |G x i - centerVec d i| < radiusVec d i := by
  obtain ⟨_,_,hp,_,he⟩ := (row_check ok).2.2 i
  refine lt_of_le_of_lt ?_ he
  rw [show G x i - centerVec d i = (G (centerVec d) i - centerVec d i) +
      (G x i - G (centerVec d) i) by ring]
  refine (abs_add_le _ _).trans (add_le_add (hc i) ?_)
  exact (row_difference h hx (center_mem ok) i).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (in_root_box.mp hx j) (hp j))

theorem rows_lipschitz (ok : rootCheck d = true) (h : RowBounds d G) :
    LipschitzOnWith ⟨(d.rate : ℝ),(row_check ok).1⟩ G (rootBox d) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (row_check ok).1 (norm_nonneg _))).mpr
  intro i
  obtain ⟨_,_,hp,hs,_⟩ := (row_check ok).2.2 i
  rw [Real.norm_eq_abs]
  refine (row_difference h hx hy i).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (norm_nonneg (x-y)))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hp j)
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (x-y) j

theorem fixed_in_box (ok : rootCheck d = true) (h : RowBounds d G) (hc : CenterBounds d G) :
    ∃! x, x ∈ rootBox d ∧ G x = x := by
  have self : MapsTo G (rootBox d) (rootBox d) :=
    fun _ hx => in_root_box.mpr fun i => (strict_image ok h hc hx i).le
  let K : ℝ≥0 := ⟨(d.rate : ℝ),(row_check ok).1⟩
  have contr : ContractingWith K (self.restrict G (rootBox d) (rootBox d)) := by
    refine ⟨NNReal.coe_lt_coe.mp ?_,?_⟩
    · exact (row_check ok).2.1
    · intro a b
      exact (rows_lipschitz ok h) a.2 b.2
  have complete : IsComplete (rootBox d) := isClosed_Icc.isComplete
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint' complete self contr
    (center_mem ok) (edist_ne_top _ _)
  refine ⟨x,⟨hx,hf⟩,?_⟩
  rintro y ⟨hy,he⟩
  have eq : (⟨y,hy⟩ : rootBox d) = ⟨x,hx⟩ :=
    contr.fixedPoint_unique' (Subtype.ext he) (Subtype.ext hf)
  exact congrArg Subtype.val eq

def newtonStep (F : RootSpace n → RootSpace n) (W : RootSpace n →L[ℝ] RootSpace n)
    (x : RootSpace n) : RootSpace n := x - W (F x)

theorem step_root {W : RootSpace n →L[ℝ] RootSpace n} (hw : Function.Injective W)
    (x : RootSpace n) : newtonStep F W x = x ↔ F x = 0 := by
  change x - W (F x) = x ↔ _
  rw [sub_eq_self]
  exact ⟨fun h => hw (h.trans W.map_zero.symm),fun h => by rw [h,map_zero]⟩

theorem certified_root {W : RootSpace n →L[ℝ] RootSpace n} (hw : Function.Injective W)
    (ok : rootCheck d = true) (h : RowBounds d (newtonStep F W))
    (hc : CenterBounds d (newtonStep F W)) :
    (∃! x, x ∈ rootBox d ∧ F x = 0) ∧
    ∀ x ∈ rootBox d, F x = 0 → ∀ i, |x i - centerVec d i| < radiusVec d i := by
  constructor
  · simpa only [step_root hw] using fixed_in_box ok h hc
  · intro x hx he i
    have f := strict_image ok h hc hx i
    rwa [(step_root hw x).mpr he] at f

theorem same_isolated_root {s t : Set (RootSpace n)} {x y : RootSpace n}
    (h : ∃! z, z ∈ s ∧ F z = 0) (hst : t ⊆ s) (hx : x ∈ t) (hy : y ∈ s)
    (ex : F x = 0) (ey : F y = 0) : x = y :=
  h.unique ⟨hst hx,ex⟩ ⟨hy,ey⟩

theorem newton_derivative {x : RootSpace n} {J : RootSpace n →L[ℝ] RootSpace n}
    (hj : HasFDerivAt F J x) (W : RootSpace n →L[ℝ] RootSpace n) :
    HasFDerivAt (newtonStep F W) (ContinuousLinearMap.id ℝ _ - W.comp J) x :=
  (hasFDerivAt_id x).sub (W.hasFDerivAt.comp x hj)

/-- All derivative bounds concern the same preconditioned map used at the center. -/
theorem jacobian_rows {W : RootSpace n →L[ℝ] RootSpace n}
    {J : RootSpace n → RootSpace n →L[ℝ] RootSpace n}
    (diff : ∀ x ∈ rootBox d, HasFDerivAt F (J x) x)
    (bounds : ∀ x ∈ rootBox d, ∀ i j,
      |(Pi.single j 1 : RootSpace n) i - W (J x (Pi.single j 1)) i| ≤ (d.bound i j : ℝ)) :
    RowBounds d (newtonStep F W) := by
  intro i
  refine ⟨fun x => (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.id ℝ _ - W.comp (J x)),fun x hx => ⟨?_,bounds x hx i⟩⟩
  exact (ContinuousLinearMap.proj i : RootSpace n →L[ℝ] ℝ).hasFDerivAt.comp x
    (newton_derivative (diff x hx) W)

def sampleRootData : RootData 1 :=
  ⟨fun _ => 0,fun _ => 1,fun _ => 1/4,fun _ _ => 1/2,1/2⟩

theorem root_check_examples :
    rootCheck sampleRootData = true ∧
    rootCheck {sampleRootData with rate := 1} = false ∧
    rootCheck {sampleRootData with err := fun _ => 1/2} = false ∧
    rootCheck {sampleRootData with radius := fun _ => 0} = false ∧
    rootCheck {sampleRootData with bound := fun _ _ => -1} = false := by
  norm_num [rootCheck,sampleRootData,Fin.forall_fin_one]

theorem reject_singular_step :
    ∃ F : RootSpace 1 → RootSpace 1, ∃ x, newtonStep F 0 x = x ∧ F x ≠ 0 := by
  refine ⟨fun _ _ => 1,0,by simp [newtonStep],?_⟩
  intro h
  exact one_ne_zero (congrFun h 0)

#print axioms RootSpace
#print axioms RootData
#print axioms rootCheck
#print axioms centerVec
#print axioms radiusVec
#print axioms rootBox
#print axioms in_root_box
#print axioms row_check
#print axioms center_mem
#print axioms RowBounds
#print axioms CenterBounds
#print axioms linear_row
#print axioms row_difference
#print axioms strict_image
#print axioms rows_lipschitz
#print axioms fixed_in_box
#print axioms newtonStep
#print axioms step_root
#print axioms certified_root
#print axioms same_isolated_root
#print axioms newton_derivative
#print axioms jacobian_rows
#print axioms sampleRootData
#print axioms root_check_examples
#print axioms reject_singular_step

end
end MaisO51
