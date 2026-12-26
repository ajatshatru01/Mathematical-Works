import MaisO51.LiftSystems

namespace MaisO51
noncomputable section
open Set MvPolynomial

theorem lifted_card {α β γ : Type} [Fintype γ] {S U : Set α} {V : Set β}
    (hs : S.Finite) (hu : U ⊆ S) (e : α → γ → β) (d : β → α)
    (hd : ∀ b, b ∈ V ↔ d b ∈ S)
    (he : ∀ a ∈ S, ∀ i, d (e a i) = a)
    (hc : ∀ b ∈ V, ∃ i, e (d b) i = b)
    (hi : ∀ a ∈ U, Function.Injective (e a)) :
    V.Finite ∧ U.ncard * Fintype.card γ ≤ V.ncard := by
  classical
  let f : α × γ → β := Function.uncurry e
  have hv : V.Finite := by
    apply ((hs.prod (finite_univ (α := γ))).image f).subset
    intro b hb
    obtain ⟨i,h⟩ := hc b hb
    exact ⟨(d b,i),⟨(hd b).mp hb,mem_univ _⟩,h⟩
  refine ⟨hv,?_⟩
  letI := hv.to_subtype
  let u : U × γ → V := fun z =>
    ⟨e z.1.val z.2,(hd _).mpr (by rw [he _ (hu z.1.property)]; exact hu z.1.property)⟩
  have h : Function.Injective u := by
    rintro ⟨a,i⟩ ⟨b,j⟩ hab
    have h' : e a.val i = e b.val j := congrArg Subtype.val hab
    have v : a = b := Subtype.ext ((he _ (hu a.property) i).symm.trans
      ((congrArg d h').trans (he _ (hu b.property) j)))
    subst b
    exact Prod.ext rfl (hi _ a.property h')
  simpa [Nat.card_prod,Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := γ)]
    using Nat.card_le_card_of_injective u h

def sqrtChoice (z : ℂ) := Classical.choose (IsAlgClosed.exists_pow_nat_eq z zero_lt_two)

def signLift (z : ℂ) (i : Bool) := if i then sqrtChoice z else -sqrtChoice z

theorem signLift_sq (z : ℂ) (i : Bool) : (signLift z i)^2 = z := by
  have h : (sqrtChoice z)^2 = z := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq z zero_lt_two)
  cases i <;> simp [signLift,h]

theorem signLift_cover {z u : ℂ} (h : u^2 = z) : ∃ i, signLift z i = u := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (signLift_sq z true).symm) with e|e
  · exact ⟨true,e.symm⟩
  · exact ⟨false,e.symm⟩

theorem signLift_inj {z : ℂ} (hz : z ≠ 0) : Function.Injective (signLift z) := by
  have h : sqrtChoice z ≠ 0 := by
    intro he
    exact hz (by simpa [signLift,he] using (signLift_sq z true).symm)
  intro i j
  cases i <;> cases j <;> simp [signLift,CharZero.neg_eq_self_iff,CharZero.eq_neg_self_iff,h]

def commonDown (x : Fin 4 → ℂ) : LevelPoint :=
  (x 0,x 3^2/x 0,x 1,x 2/x 0)

theorem common_roots (p : Parameters) (m : ℝ) (x : Fin 4 → ℂ) :
    x ∈ openRoots (commonSystem p.S p.I p.lam m) (X 0) ↔
    commonDown x ∈ levelLocus p m .common := by
  simp only [openRoots,Set.mem_setOf_eq,eval_X,commonDown,levelLocus,StationaryLevel]
  by_cases hx : x 0 = 0
  · simp [hx]
  simp only [Fin.forall_fin_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,show (2 : Fin 3).succ = 3 by rfl,IsEmpty.forall_iff,
    commonSystem_eval0 _ _ _ _ x hx,
    commonSystem_eval1 _ _ _ _ x hx,
    commonSystem_eval2 _ _ _ _ x hx,
    commonSystem_eval3 _ _ _ _ x hx,
    mul_eq_zero,pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0),
    hx,not_false_eq_true,false_or,true_and,and_true]


def mixedDown (x : Fin 4 → ℂ) : LevelPoint :=
  (x 0,x 3^2/x 0,x 1,x 2^2/x 0)

theorem mixed_roots (p : Parameters) (m : ℝ) (x : Fin 4 → ℂ) :
    x ∈ openRoots (mixedSystem p.S p.I p.lam m) (X 0) ↔
    mixedDown x ∈ levelLocus p m .mixed := by
  simp only [openRoots,Set.mem_setOf_eq,eval_X,mixedDown,levelLocus,StationaryLevel]
  by_cases hx : x 0 = 0
  · simp [hx]
  simp only [Fin.forall_fin_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,show (2 : Fin 3).succ = 3 by rfl,IsEmpty.forall_iff,
    mixedSystem_eval0 _ _ _ _ x hx,
    mixedSystem_eval1 _ _ _ _ x hx,
    mixedSystem_eval2 _ _ _ _ x hx,
    mixedSystem_eval3 _ _ _ _ x hx,
    mul_eq_zero,pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0),
    hx,not_false_eq_true,false_or,true_and,and_true]


def affineDown (x : Fin 3 → ℂ) : AffinePoint :=
  (x 0,x 2^2/x 0,x 1/x 0)

theorem affine_roots (p : Parameters) (m : ℝ) (x : Fin 3 → ℂ) :
    x ∈ openRoots (affineSystem p.S p.I p.lam m) (X 0) ↔
    affineDown x ∈ affineLocus p m := by
  simp only [openRoots,Set.mem_setOf_eq,eval_X,affineDown,affineLocus]
  by_cases hx : x 0 = 0
  · simp [hx]
  simp only [Fin.forall_fin_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,show (2 : Fin 3).succ = 3 by rfl,IsEmpty.forall_iff,
    affineSystem_eval0 _ _ _ _ x hx,
    affineSystem_eval1 _ _ _ _ x hx,
    affineSystem_eval2 _ _ _ _ x hx,mul_assoc,
    mul_eq_zero,pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0),
    hx,not_false_eq_true,false_or,true_and,and_true]


def commonPhysical (p : Parameters) (m : ℝ) : Set LevelPoint :=
  {z ∈ levelLocus p m .common | z.2.1 ≠ 0}

theorem common_card {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    (commonPhysical p m).ncard ≤ 300 := by
  let e (z : LevelPoint) (i : Bool) : Fin 4 → ℂ :=
    ![z.1,z.2.2.1,z.2.2.2*z.1,signLift (z.2.1*z.1) i]
  have he (z : LevelPoint) (hz : z ∈ levelLocus p m .common) (i) : commonDown (e z i) = z := by
    have h : z.1 ≠ 0 := hz.1
    simp [commonDown,e,signLift_sq,h]
  have hc (x : Fin 4 → ℂ) (hx : x ∈ openRoots (commonSystem p.S p.I p.lam m) (X 0)) :
      ∃ i, e (commonDown x) i = x := by
    have h : x 0 ≠ 0 := by simpa using hx.1
    obtain ⟨j,hj⟩ := signLift_cover (rfl : x 3 ^ 2 = _)
    refine ⟨j,?_⟩
    funext i
    fin_cases i <;> simp [e,commonDown,h,hj]
  have hi (z : LevelPoint) (hz : z ∈ commonPhysical p m) : Function.Injective (e z) := by
    intro i j hij
    apply signLift_inj (mul_ne_zero hz.2 hz.1.1)
    exact congrFun hij 3
  obtain ⟨hv,hl⟩ := lifted_card (full_level_finite hp hm .common)
    (U := commonPhysical p m) (fun _ h => h.1) e commonDown (common_roots p m) he hc hi
  have hb := bezout_open hv ![5,5,6,4] (commonSystem_degree _ _ _ _)
  have hc' := hl.trans hb
  norm_num [Fin.prod_univ_succ] at hc'
  omega

def mixedPhysical (p : Parameters) (m : ℝ) : Set LevelPoint :=
  {z ∈ levelLocus p m .mixed | z.2.1 ≠ 0 ∧ z.2.2.2 ≠ 0}

theorem mixed_card {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    (mixedPhysical p m).ncard ≤ 120 := by
  let e (z : LevelPoint) (i : Bool × Bool) : Fin 4 → ℂ :=
    ![z.1,z.2.2.1,signLift (z.2.2.2*z.1) i.2,signLift (z.2.1*z.1) i.1]
  have he (z : LevelPoint) (hz : z ∈ levelLocus p m .mixed) (i) : mixedDown (e z i) = z := by
    have h : z.1 ≠ 0 := hz.1
    simp [mixedDown,e,signLift_sq,h]
  have hc (x : Fin 4 → ℂ) (hx : x ∈ openRoots (mixedSystem p.S p.I p.lam m) (X 0)) :
      ∃ i, e (mixedDown x) i = x := by
    have h : x 0 ≠ 0 := by simpa using hx.1
    obtain ⟨j,hj⟩ := signLift_cover (rfl : x 3 ^ 2 = _)
    obtain ⟨l,hl⟩ := signLift_cover (rfl : x 2 ^ 2 = _)
    refine ⟨(j,l),?_⟩
    funext i
    fin_cases i <;> simp [e,mixedDown,h,hj,hl]
  have hi (z : LevelPoint) (hz : z ∈ mixedPhysical p m) : Function.Injective (e z) := by
    intro i j hij
    apply Prod.ext
    · apply signLift_inj (mul_ne_zero hz.2.1 hz.1.1)
      exact congrFun hij 3
    · apply signLift_inj (mul_ne_zero hz.2.2 hz.1.1)
      exact congrFun hij 2
  obtain ⟨hv,hl⟩ := lifted_card (full_level_finite hp hm .mixed)
    (U := mixedPhysical p m) (fun _ h => h.1) e mixedDown (mixed_roots p m) he hc hi
  have hb := bezout_open hv ![5,4,6,4] (mixedSystem_degree _ _ _ _)
  have hc' := hl.trans hb
  norm_num [Fin.prod_univ_succ] at hc'
  omega

def affinePhysical (p : Parameters) (m : ℝ) : Set AffinePoint :=
  {z ∈ affineLocus p m | z.2.1 ≠ 0}

theorem affine_card {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    (affinePhysical p m).ncard ≤ 50 := by
  let e (z : AffinePoint) (i : Bool) : Fin 3 → ℂ :=
    ![z.1,z.2.2*z.1,signLift (z.2.1*z.1) i]
  have he (z : AffinePoint) (hz : z ∈ affineLocus p m) (i) : affineDown (e z i) = z := by
    have h : z.1 ≠ 0 := hz.1
    simp [affineDown,e,signLift_sq,h]
  have hc (x : Fin 3 → ℂ) (hx : x ∈ openRoots (affineSystem p.S p.I p.lam m) (X 0)) :
      ∃ i, e (affineDown x) i = x := by
    have h : x 0 ≠ 0 := by simpa using hx.1
    obtain ⟨j,hj⟩ := signLift_cover (rfl : x 2 ^ 2 = _)
    refine ⟨j,?_⟩
    funext i
    fin_cases i <;> simp [e,affineDown,h,hj]
  have hi (z : AffinePoint) (hz : z ∈ affinePhysical p m) : Function.Injective (e z) := by
    intro i j hij
    apply signLift_inj (mul_ne_zero hz.2 hz.1.1)
    exact congrFun hij 2
  obtain ⟨hv,hl⟩ := lifted_card (affine_level_finite hp hm)
    (U := affinePhysical p m) (fun _ h => h.1) e affineDown (affine_roots p m) he hc hi
  have hb := bezout_open hv ![5,5,4] (affineSystem_degree _ _ _ _)
  have hc' := hl.trans hb
  norm_num [Fin.prod_univ_succ] at hc'
  omega

#print axioms lifted_card
#print axioms sqrtChoice
#print axioms signLift
#print axioms signLift_sq
#print axioms signLift_cover
#print axioms signLift_inj
#print axioms commonDown
#print axioms common_roots
#print axioms mixedDown
#print axioms mixed_roots
#print axioms affineDown
#print axioms affine_roots
#print axioms commonPhysical
#print axioms common_card
#print axioms mixedPhysical
#print axioms mixed_card
#print axioms affinePhysical
#print axioms affine_card

end
end MaisO51
