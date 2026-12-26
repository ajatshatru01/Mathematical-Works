import MaisO51.SignCover
import MaisO51.RootBounds

/-! A rational interval implementation of the row and center obligations. -/
namespace MaisO51

variable {n : ℕ} {d : RootData n} {x : RootSpace n}

def rationalRect (d : RootData n) : RationalBox n :=
  fun i => (d.center i - d.radius i,d.center i + d.radius i)

def centerRect (d : RootData n) : RationalBox n := fun i => (d.center i,d.center i)

theorem rect_iff : InBox (rationalRect d) x ↔ x ∈ rootBox d := by
  simp only [InBox,rationalRect,Encloses,Rat.cast_add,Rat.cast_sub,rootBox,Set.mem_Icc,
    Pi.le_def,Pi.sub_apply,Pi.add_apply,centerVec,radiusVec,forall_and]

theorem center_rect (d : RootData n) : InBox (centerRect d) (centerVec d) :=
  fun _ => ⟨le_rfl,le_rfl⟩

abbrev FractionTerm (n : ℕ) := Term n × Term n

def absCheck (b : RationalBox n) (r : FractionTerm n) (u : ℚ) : Bool :=
  let num := termBounds b r.1
  let den := (termBounds b r.2).1
  decide (0 < den ∧ 0 ≤ u ∧ -num.1 ≤ u*den ∧ num.2 ≤ u*den)

def FractionIdentity (x : RootSpace n) (r : FractionTerm n) (v : ℝ) : Prop :=
  v * evalTerm x r.2 = evalTerm x r.1

theorem abs_check_sound {b : RationalBox n} {r : FractionTerm n} {v : ℝ} {u : ℚ}
    (ok : absCheck b r u = true) (hx : InBox b x) (he : FractionIdentity x r v) :
    |v| ≤ (u : ℝ) := by
  simp only [absCheck,decide_eq_true_eq] at ok
  obtain ⟨hd,hu,hl,hh⟩ := ok
  obtain ⟨a,k⟩ := term_enclosure hx r.1
  have l := (term_enclosure hx r.2).1
  have hp := (Rat.cast_pos.mpr hd).trans_le l
  apply le_of_mul_le_mul_right _ hp
  have m := mul_le_mul_of_nonneg_left l (Rat.cast_nonneg.mpr hu)
  apply le_trans _ m
  rw [show |v| * evalTerm x r.2 = |v * evalTerm x r.2| by rw [abs_mul,abs_of_pos hp]]
  unfold FractionIdentity at he
  rw [he,abs_le]
  have h₁ : -((termBounds b r.1).1 : ℝ) ≤ (u : ℝ) * (termBounds b r.2).1 := by exact_mod_cast hl
  have h₂ : ((termBounds b r.1).2 : ℝ) ≤ (u : ℝ) * (termBounds b r.2).1 := by exact_mod_cast hh
  exact ⟨(neg_le.mp h₁).trans a,k.trans h₂⟩

structure RootTerms (n : ℕ) where
  residual : Fin n → FractionTerm n
  entry : Fin n → Fin n → FractionTerm n

def intervalRootCheck (d : RootData n) (r : RootTerms n) : Bool :=
  rootCheck d && decide (∀ i,
    absCheck (centerRect d) (r.residual i) (d.err i) = true ∧
    ∀ j, absCheck (rationalRect d) (r.entry i j) (d.bound i j) = true)

def RootIdentities (d : RootData n) (r : RootTerms n) (G : RootSpace n → RootSpace n) : Prop :=
  ∀ i, FractionIdentity (centerVec d) (r.residual i) (G (centerVec d) i - centerVec d i) ∧
    ∃ L : RootSpace n → RootSpace n →L[ℝ] ℝ, ∀ x ∈ rootBox d,
      HasFDerivAt (fun y => G y i) (L x) x ∧
      ∀ j, FractionIdentity x (r.entry i j) (L x (Pi.single j 1))

theorem interval_root_sound {F : RootSpace n → RootSpace n} {r : RootTerms n}
    {W : RootSpace n →L[ℝ] RootSpace n} (hw : Function.Injective W)
    (ok : intervalRootCheck d r = true) (he : RootIdentities d r (newtonStep F W)) :
    (∃! x, x ∈ rootBox d ∧ F x = 0) ∧
    ∀ x ∈ rootBox d, F x = 0 → ∀ i, |x i - centerVec d i| < radiusVec d i := by
  simp only [intervalRootCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine certified_root hw ok.1 ?_ ?_
  · intro i
    obtain ⟨L,h⟩ := (he i).2
    refine ⟨L,fun x hx => ⟨(h x hx).1,fun j => ?_⟩⟩
    exact abs_check_sound ((ok.2 i).2 j) (rect_iff.mpr hx) ((h x hx).2 j)
  · exact fun i => abs_check_sound (ok.2 i).1 (center_rect d) (he i).1

def sqrtData : RootData 1 :=
  ⟨fun _ => 3/2,fun _ => 1/2,fun _ => 1/12,fun _ _ => 1/3,1/3⟩

def sqrtTerms : RootTerms 1 :=
  ⟨fun _ => (.int (0,1),.int (12,0)),
   fun _ _ => (.plus (.int (3,0)) (.times (.int (0,2)) (.var 0)),.int (3,0))⟩

theorem sqrt_check : intervalRootCheck sqrtData sqrtTerms = true := by
  norm_num [intervalRootCheck,rootCheck,sqrtData,sqrtTerms,absCheck,termBounds,
    addBounds,mulBounds,rationalRect,centerRect,Fin.forall_fin_one]

theorem reject_pole : absCheck (n := 1) (fun _ => (-1,1)) (.int (0,0),.var 0) 1 = false := by
  norm_num [absCheck,termBounds]

noncomputable section

def sqrtResidual (x : RootSpace 1) : RootSpace 1 := fun i => (x i ^ 2 - 2)/3

theorem sqrt_identities :
    RootIdentities sqrtData sqrtTerms (newtonStep sqrtResidual (ContinuousLinearMap.id ℝ _)) := by
  intro i
  constructor
  · norm_num [FractionIdentity,centerVec,sqrtData,newtonStep,sqrtResidual,sqrtTerms,evalTerm,intReal]
  · let L : RootSpace 1 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    refine ⟨fun x => L - (1/3 : ℝ) • ((x i) • L + (x i) • L),fun x _ => ⟨?_,?_⟩⟩
    · have h := L.hasFDerivAt (x := x)
      have a := h.sub (((h.mul h).sub_const 2).const_mul (1/3 : ℝ))
      simpa only [newtonStep,sqrtResidual,ContinuousLinearMap.id_apply,Pi.sub_apply,
        L,ContinuousLinearMap.proj_apply,sq,div_eq_inv_mul,one_div,mul_one] using a
    · intro j
      have eq : j = i := Subsingleton.elim _ _
      subst j
      have ei : i = 0 := Subsingleton.elim _ _
      simp [FractionIdentity,L,sqrtTerms,evalTerm,intReal,ei]
      ring

theorem sqrt_isolated :
    ∃! x, x ∈ rootBox sqrtData ∧ sqrtResidual x = 0 :=
  (interval_root_sound (W := ContinuousLinearMap.id ℝ _) (fun _ _ h => h)
    sqrt_check sqrt_identities).1

def sqrtCode : AlgCode := ([(0,2),(0,0),(1,0)],((1,0),0),((2,0),0))

theorem sqrt_code_equiv (v : ℝ) : rootOf sqrtCode v ↔ 1 < v ∧ v < 2 ∧ v^2 = 2 := by
  norm_num [rootOf,sqrtCode,ratReal,intReal]
  intro _ _
  constructor <;> intro e <;> nlinarith

theorem sqrt_represents : ∃ v, Represents sqrtCode v := by
  obtain ⟨h,hi⟩ := interval_root_sound (W := ContinuousLinearMap.id ℝ _) (fun _ _ h => h)
    sqrt_check sqrt_identities
  obtain ⟨x,⟨hx,he⟩,hu⟩ := h
  have strict := hi x hx he 0
  norm_num [abs_lt,centerVec,radiusVec,sqrtData] at strict
  have e := congrFun he 0
  change (x 0 ^ 2 - 2)/3 = 0 at e
  refine ⟨x 0,(sqrt_code_equiv _).mpr ⟨by linarith,by linarith,by linarith⟩,?_⟩
  intro y hy
  obtain ⟨lo,up,eq⟩ := (sqrt_code_equiv y).mp hy
  have hbox : (fun _ : Fin 1 => y) ∈ rootBox sqrtData := by
    rw [in_root_box]
    intro i
    norm_num [centerVec,radiusVec,sqrtData,abs_le]
    constructor <;> linarith
  have hr : sqrtResidual (fun _ => y) = 0 := by
    funext i
    simp [sqrtResidual,eq]
  exact congrFun (hu _ ⟨hbox,hr⟩) 0

#print axioms rationalRect
#print axioms centerRect
#print axioms rect_iff
#print axioms center_rect
#print axioms FractionTerm
#print axioms absCheck
#print axioms FractionIdentity
#print axioms abs_check_sound
#print axioms RootTerms
#print axioms intervalRootCheck
#print axioms RootIdentities
#print axioms interval_root_sound
#print axioms sqrtData
#print axioms sqrtTerms
#print axioms sqrt_check
#print axioms reject_pole
#print axioms sqrtResidual
#print axioms sqrt_identities
#print axioms sqrt_isolated
#print axioms sqrtCode
#print axioms sqrt_code_equiv
#print axioms sqrt_represents

end
end MaisO51
