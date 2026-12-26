import MaisO51.Jets
import Mathlib.Algebra.MvPolynomial.Equiv

namespace MaisO51
noncomputable section
open MvPolynomial Module
variable {K σ : Type} [Field K]
local notation "A" => MvPolynomial σ K
local notation "B" => Polynomial (MvPolynomial σ K)

def openRoots (f : σ → A) (g : A) :=
  {x : σ → K | eval x g ≠ 0 ∧ ∀ i, eval x (f i) = 0}

def specializeAt (t : K) (x : σ → K) : B →+* K :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (eval x))

theorem specializeAt_C (t : K) (x : σ → K) (p : A) :
    specializeAt t x (Polynomial.C p) = eval x p := by simp [specializeAt]

theorem specializeAt_X (t : K) (x : σ → K) :
    specializeAt t x Polynomial.X = t := by simp [specializeAt]

theorem specializeAt_smul (t : K) (x : σ → K) (c : K) (p : B) :
    specializeAt t x (c • p) = c * specializeAt t x p := by
  rw [Algebra.smul_def,Polynomial.algebraMap_apply,algebraMap_eq,map_mul,specializeAt_C,eval_C]


theorem no_finite_open [Fintype σ] [IsAlgClosed K] {ι : Type} [Fintype ι]
    (f : ι → A) (g : A)
    (hf : {x : σ → K | eval x g ≠ 0 ∧ ∀ i, eval x (f i) = 0}.Finite)
    (hne : ∃ x : σ → K, eval x g ≠ 0 ∧ ∀ i, eval x (f i) = 0) :
    Fintype.card σ ≤ Fintype.card ι := by
  classical
  let F : Option ι → MvPolynomial (Option σ) K :=
    fun i => i.elim (X none * rename some g - 1) (fun j => rename some (f j))
  let e (x : σ → K) := fun i : Option σ => i.elim (eval x g)⁻¹ x
  have he : zeroLocus (Ideal.span (Set.range F)) =
      e '' {x : σ → K | eval x g ≠ 0 ∧ ∀ i, eval x (f i) = 0} := by
    rw [zeroLocus_span]
    ext y
    simp only [Set.mem_setOf_eq,Set.forall_mem_range,Set.mem_image]
    constructor
    · intro h
      have u := h none
      simp only [F,Option.elim_none,map_sub,map_mul,eval_X,eval_rename,map_one,sub_eq_zero] at u
      refine ⟨y ∘ some,⟨right_ne_zero_of_mul_eq_one u,fun i => ?_⟩,?_⟩
      · simpa only [F,Option.elim_some,eval_rename] using h (some i)
      · funext i
        cases i with
        | none => exact (eq_inv_of_mul_eq_one_left u).symm
        | some => rfl
    · rintro ⟨x,⟨hn,hx⟩,rfl⟩ (_|i)
      · simp [F,e,eval_rename,Function.comp_def,hn]
      · simpa [F,e,eval_rename,Function.comp_def] using hx i
  have h := finite_locus_dimension F (he ▸ hf.image e) (by rw [he]; exact Set.Nonempty.image e hne)
  simpa using h

theorem deformation_zero [Fintype σ] [IsAlgClosed K] {f : σ → A} {g : A}
    (hf : (openRoots f g).Finite) (D : σ → A) (p : B)
    (hp : ∀ (t : K) (x : σ → K), t ≠ 0 →
      (∀ i, eval x (f i) + t * eval x (D i) = 0) → specializeAt t x p = 0)
    {x : σ → K} (hx : x ∈ openRoots f g) : specializeAt 0 x p = 0 := by
  classical
  let F (i : σ) := rename some (f i) + X none * rename some (D i)
  let G := rename some g * (optionEquivLeft K σ).symm p
  let e (u : σ → K) := fun i : Option σ => i.elim 0 u
  have he (y : Option σ → K) :
      eval y G = eval (y ∘ some) g * specializeAt (y none) (y ∘ some) p := by
    unfold G
    rw [map_mul,eval_rename]
    apply congrArg (eval (y ∘ some) g * ·)
    have h := optionEquivLeft_elim_eval K σ (y ∘ some) (y none) ((optionEquivLeft K σ).symm p)
    rw [AlgEquiv.apply_symm_apply,show (fun i : Option σ => i.elim (y none) (y ∘ some)) = y by
      funext i; cases i <;> rfl] at h
    exact h
  by_contra hn
  have h : Fintype.card (Option σ) ≤ Fintype.card σ := by
    apply no_finite_open F G
    · apply (hf.image e).subset
      rintro y ⟨hy,hu⟩
      rw [he] at hy
      simp only [F,map_add,map_mul,eval_X,eval_rename] at hu
      have ht : y none = 0 := by
        by_contra ht
        exact hy (by rw [hp _ _ ht hu,mul_zero])
      refine ⟨y ∘ some,⟨left_ne_zero_of_mul hy,?_⟩,?_⟩
      · simpa [ht] using hu
      · funext i
        cases i with
        | none => exact ht.symm
        | some => rfl
    · refine ⟨e x,?_,?_⟩
      · rw [he]
        exact mul_ne_zero hx.1 hn
      · simpa [F,e,eval_rename,Function.comp_def] using hx.2
  simp at h


theorem point_separators {S : Set (σ → K)} [Fintype S] [DecidableEq S] :
    ∃ P : S → A, ∀ a b : S, eval b.val (P a) = if a = b then 1 else 0 := by
  classical
  have h (a b : S) : ∃ p : A, eval a.val p = 1 ∧ (a ≠ b → eval b.val p = 0) := by
    by_cases hab : a = b
    · exact ⟨1,map_one _,fun hn => (hn hab).elim⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt Subtype.ext hab)
    refine ⟨(X i - C (b.val i)) * C (a.val i - b.val i)⁻¹,?_,?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  choose p hp using h
  refine ⟨fun a => ∏ b, p a b,fun a b => ?_⟩
  rw [map_prod]
  split
  · subst b
    exact Finset.prod_eq_one fun i _ => (hp a i).1
  · exact Finset.prod_eq_zero (Finset.mem_univ b) ((hp a b).2 ‹_›)

def slicePoly (p : A) (j : ℕ) : B := Polynomial.C p * Polynomial.X ^ j

theorem slice_independence [Fintype σ] [IsAlgClosed K] {f : σ → A} {g : A}
    (hf : (openRoots f g).Finite) [Fintype (openRoots f g)] [DecidableEq (openRoots f g)]
    (D : σ → A) (P : openRoots f g → A)
    (hP : ∀ a b : openRoots f g, eval b.val (P a) = if a = b then 1 else 0)
    {k : ℕ} (c : Fin k × openRoots f g → K)
    (h : ∀ (t : K) (x : σ → K), t ≠ 0 →
      (∀ i, eval x (f i) + t * eval x (D i) = 0) →
      specializeAt t x (∑ a, c a • slicePoly (P a.2) a.1.val) = 0) :
    ∀ a, c a = 0 := by
  classical
  by_contra! hn
  let S := Finset.univ.filter (fun a => c a ≠ 0)
  have hS : ∀ a, a ∈ S ↔ c a ≠ 0 := by simp [S]
  obtain ⟨a,ha,hl⟩ := Finset.exists_min_image S (fun a => a.1.val)
    (by obtain ⟨b,hb⟩ := hn; exact ⟨b,(hS b).mpr hb⟩)
  let p := ∑ b ∈ S, c b • slicePoly (P b.2) (b.1.val - a.1.val)
  have hp (t : K) (x : σ → K) (ht : t ≠ 0)
      (hx : ∀ i, eval x (f i) + t * eval x (D i) = 0) : specializeAt t x p = 0 := by
    apply (mul_eq_zero.mp (show specializeAt t x p * t^a.1.val = 0 from ?_)).resolve_right
      (pow_ne_zero _ ht)
    rw [← h t x ht hx]
    simp only [p,map_sum, specializeAt_smul,slicePoly,map_mul,map_pow,specializeAt_X,Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => by
      simp [not_ne_iff.mp (mt (hS b).mpr hb)])]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_assoc,mul_assoc,← pow_add,Nat.sub_add_cancel (hl b hb)]
  have hz := deformation_zero hf D p hp a.2.property
  simp only [p,map_sum,specializeAt_smul,slicePoly,map_mul,map_pow,specializeAt_X,
    specializeAt_C,hP] at hz
  rw [Finset.sum_eq_single_of_mem a ha] at hz
  · exact (hS a).mp ha (by simpa using hz)
  · intro b hb hba
    by_cases he : b.2 = a.2
    · have u : a.1.val < b.1.val := lt_of_le_of_ne (hl b hb)
        (fun e => hba (Prod.ext (Fin.ext e.symm) he))
      simp [zero_pow (Nat.sub_pos_of_lt u).ne']
    · simp [he]


theorem diagonal_independence {ι : Type} [Fintype ι] (e : ι → σ →₀ ℕ)
    (he : Function.Injective e) (q : ι → A) {k : ℕ} (c : Fin k × ι → K)
    (h : ∑ a, c a • (slicePoly (q a.2) a.1.val +
       slicePoly (monomial (e a.2) 1) (a.1.val+1)) = 0) : ∀ a, c a = 0 := by
  classical
  by_contra! hn
  let S := Finset.univ.filter (fun a => c a ≠ 0)
  have hS : ∀ a, a ∈ S ↔ c a ≠ 0 := by simp [S]
  obtain ⟨a,ha,hl⟩ := Finset.exists_max_image S (fun a => a.1.val)
    (by obtain ⟨b,hb⟩ := hn; exact ⟨b,(hS b).mpr hb⟩)
  have hh := congrArg (fun p : B => coeff (e a.2) (p.coeff (a.1.val+1))) h
  simp only [slicePoly,Polynomial.finset_sum_coeff,Polynomial.coeff_smul,Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,coeff_sum,coeff_zero] at hh
  rw [Finset.sum_eq_single a] at hh
  · exact (hS a).mp ha (by simpa [coeff_smul,coeff_monomial] using hh)
  · intro b _ hba
    by_cases hb : c b = 0
    · simp [hb]
    have u := hl b ((hS b).mpr hb)
    change b.1.val ≤ a.1.val at u
    have h1 : a.1.val + 1 ≠ b.1.val := by omega
    by_cases h2 : a.1.val = b.1.val
    · have hn : e b.2 ≠ e a.2 := fun h => hba (Prod.ext (Fin.ext h2.symm) (he h))
      simp [h1,h2,coeff_smul,coeff_monomial,hn]
    · simp [h1,h2]
  · simp

theorem deformation_independent [Fintype σ] [IsAlgClosed K] {f : σ → A} {g : A}
    (hf : (openRoots f g).Finite) [Fintype (openRoots f g)] [DecidableEq (openRoots f g)]
    (D : σ → A) (P : openRoots f g → A)
    (hP : ∀ a b : openRoots f g, eval b.val (P a) = if a = b then 1 else 0)
    {ι : Type} [Fintype ι] (e : ι → σ →₀ ℕ) (he : Function.Injective e) (q : ι → A)
    (hq : ∀ (t : K) (x : σ → K), (∀ i, eval x (f i) + t * eval x (D i) = 0) →
      ∀ a, eval x (q a) + t * eval x (monomial (e a) 1) = 0)
    (k : ℕ) : LinearIndependent K (Sum.elim
      (fun a : Fin k × openRoots f g => slicePoly (P a.2) a.1.val)
      (fun a : Fin k × ι => slicePoly (q a.2) a.1.val +
       slicePoly (monomial (e a.2) 1) (a.1.val+1))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl,Sum.elim_inr] at hc
  have hl : ∀ a, c (.inl a) = 0 := by
    apply slice_independence hf D P hP
    intro t x ht hx
    have hh := congrArg (specializeAt t x) hc
    rw [map_add,map_zero] at hh
    apply (add_eq_zero_iff_eq_neg.mp hh).trans
    rw [map_sum,Finset.sum_eq_zero,neg_zero]
    intro a _
    rw [specializeAt_smul,map_add]
    simp only [slicePoly,map_mul,specializeAt_C,map_pow,specializeAt_X,pow_succ']
    rw [← mul_assoc,mul_comm (eval x (monomial _ _)) t,← add_mul,hq t x hx,zero_mul,mul_zero]
  simp only [hl,zero_smul,Finset.sum_const_zero,zero_add] at hc
  exact Sum.rec hl (diagonal_independence e he q (fun a => c (.inr a)) hc)


#print axioms openRoots
#print axioms specializeAt
#print axioms specializeAt_C
#print axioms specializeAt_X
#print axioms specializeAt_smul
#print axioms no_finite_open
#print axioms deformation_zero
#print axioms point_separators
#print axioms slicePoly
#print axioms slice_independence
#print axioms diagonal_independence
#print axioms deformation_independent

end
end MaisO51
