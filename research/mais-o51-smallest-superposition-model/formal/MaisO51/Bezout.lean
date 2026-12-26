import Mathlib.Data.Set.Card
import MaisO51.Deform

namespace MaisO51
noncomputable section
open MvPolynomial Module
variable {K σ : Type} [Field K]
local notation "A" => MvPolynomial σ K
local notation "B" => Polynomial (MvPolynomial σ K)

abbrev TruncExp (σ : Type) (N : ℕ) := {e : σ →₀ ℕ // e.degree ≤ N}

def truncFamily (K σ : Type) [Field K] (N k : ℕ) (a : Fin (k+1) × TruncExp σ N) :
    Polynomial (MvPolynomial σ K) := slicePoly (monomial a.2.val 1) a.1.val

theorem trunc_member {N k j : ℕ} {p : A} (hp : p.totalDegree ≤ N) (hj : j ≤ k) :
    slicePoly p j ∈ Submodule.span K (Set.range (truncFamily K σ N k)) := by
  classical
  unfold slicePoly
  rw [as_sum p,map_sum,Finset.sum_mul]
  apply Submodule.sum_mem
  intro e he
  have he' : e.degree ≤ N := le_trans (le_of_not_gt
    (fun h => (mem_support_iff.mp he) (coeff_eq_zero_of_totalDegree_lt h))) hp
  have h : truncFamily K σ N k (⟨j,Nat.lt_succ_of_le hj⟩,⟨e,he'⟩) ∈
      Submodule.span K (Set.range (truncFamily K σ N k)) :=
    Submodule.subset_span (Set.mem_range_self _)
  have hs := Submodule.smul_mem _ (coeff e p) h
  simpa [truncFamily,slicePoly,Algebra.smul_def,Polynomial.algebraMap_apply,
    algebraMap_eq,← mul_assoc,← map_mul,MvPolynomial.C_mul_monomial] using hs

theorem outside_box {d : σ → ℕ} {f : σ → A} (hd : ∀ i, (f i).totalDegree ≤ d i)
    (e : σ →₀ ℕ) (he : ¬∀ i, e i < d i) :
    ∃ q : A, q.totalDegree ≤ e.degree ∧
      ∀ (t : K) (x : σ → K), (∀ i, eval x (f i) + t * eval x (X i ^ d i) = 0) →
        eval x q + t * eval x (monomial e 1) = 0 := by
  classical
  push_neg at he
  obtain ⟨i,hi⟩ := he
  let a := e - Finsupp.single i (d i)
  have h : a + Finsupp.single i (d i) = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hh : a.degree + d i = e.degree := by
    simpa using congrArg Finsupp.degree h
  refine ⟨monomial a 1 * f i,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [← hh]
    exact Nat.add_le_add (totalDegree_monomial_le _ _) (hd i)
  · intro t x hx
    have eq : (monomial e 1 : A) = monomial a 1 * X i ^ d i := by
      rw [X_pow_eq_monomial,monomial_mul,h,one_mul]
    rw [eq,map_mul,map_mul,mul_left_comm t,← mul_add,hx,mul_zero]

theorem bezout_open [Fintype σ] [IsAlgClosed K] {f : σ → A} {g : A}
    (hf : (openRoots f g).Finite) (d : σ → ℕ) (hd : ∀ i, (f i).totalDegree ≤ d i) :
    (openRoots f g).ncard ≤ ∏ i, d i := by
  classical
  letI := hf.fintype
  obtain ⟨P,hP⟩ := point_separators (S := openRoots f g)
  let N := Finset.univ.sup (fun a => (P a).totalDegree)
  letI : Fintype (TruncExp σ N) := (Finsupp.finite_of_degree_le (σ := σ) N).fintype
  let small (a : TruncExp σ N) := ∀ i, a.val i < d i
  let E := {a : TruncExp σ N // ¬ small a}
  let e (a : E) := a.val.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  choose q hq hv using fun a : E => outside_box hd (e a) a.property
  let M := Fintype.card (TruncExp σ N)
  let k := M+1
  have hi := deformation_independent hf (fun i => X i ^ d i) P hP e he q
    (fun t x hx a => hv a t x hx) k
  have hle : Fintype.card (Fin k × openRoots f g ⊕ Fin k × E) ≤
      Fintype.card (Fin (k+1) × TruncExp σ N) := by
    rw [← finrank_span_eq_card hi]
    apply le_trans _ (finrank_range_le_card (R := K) (truncFamily K σ N k))
    haveI := Module.Finite.span_of_finite K (Set.finite_range (truncFamily K σ N k))
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    cases a with
    | inl a => exact trunc_member (Finset.le_sup (f := fun b => (P b).totalDegree)
        (Finset.mem_univ a.2)) a.1.isLt.le
    | inr a =>
      apply Submodule.add_mem
      · exact trunc_member ((hq a.2).trans a.2.val.property) a.1.isLt.le
      · exact trunc_member ((totalDegree_monomial_le _ _).trans a.2.val.property) a.1.isLt
  have hbox : Fintype.card {a // small a} ≤ ∏ i, d i := by
    let u : {a // small a} → ∀ i, Fin (d i) := fun a i => ⟨a.val.val i,a.property i⟩
    have hu : Function.Injective u := by
      intro a b h
      exact Subtype.ext (Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective u hu
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,E,
    Fintype.card_subtype_compl] at hle
  rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  apply le_trans _ hbox
  by_contra! hn
  have h1 : M+1 ≤ Fintype.card (openRoots f g) + (M - Fintype.card {a // small a}) := by omega
  have h2 := Nat.mul_le_mul_left k h1
  rw [← mul_add,add_mul k 1,one_mul] at hle
  rw [mul_add,mul_one] at h2
  change k * _ ≤ k * M + M at hle
  have h3 := h2.trans hle
  exact Nat.not_succ_le_self _ (Nat.le_of_add_le_add_left h3)

/-- Each root is isolated among all solutions by a principal open neighbourhood.
    No finiteness assumption is made on the other components or on S. -/
theorem bezout_isolated [Fintype σ] [IsAlgClosed K] {f : σ → A}
    (d : σ → ℕ) (hd : ∀ i, (f i).totalDegree ≤ d i) (S : Set (σ → K))
    (hs : ∀ a ∈ S, ∃ p : A, openRoots f p = {a}) :
    S.Finite ∧ S.ncard ≤ ∏ i, d i := by
  classical
  have bound (T : Set (σ → K)) (ht : T ⊆ S) (hf : T.Finite) :
      T.ncard ≤ ∏ i, d i := by
    letI := hf.fintype
    choose p hp using fun a : T => hs a.val (ht a.property)
    let g := ∑ a, p a
    have eq : T = openRoots f g := by
      ext x
      constructor
      · intro hx
        let a : T := ⟨x,hx⟩
        have ha : x ∈ openRoots f (p a) := by rw [hp]; exact rfl
        refine ⟨?_,ha.2⟩
        unfold g
        rw [map_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
        · exact ha.1
        intro b _ hba
        by_contra hn
        have h : x ∈ openRoots f (p b) := ⟨hn,ha.2⟩
        rw [hp,Set.mem_singleton_iff] at h
        exact hba (Subtype.ext h.symm)
      · rintro ⟨hn,hx⟩
        by_contra h
        apply hn
        unfold g
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro a _
        by_contra hu
        have hv : x ∈ openRoots f (p a) := ⟨hu,hx⟩
        rw [hp,Set.mem_singleton_iff] at hv
        exact h (hv.symm ▸ a.property)
    rw [eq] at hf ⊢
    exact bezout_open hf d hd
  have hfin : S.Finite := by
    by_contra h
    obtain ⟨T,ht,hf,he⟩ := Set.Infinite.exists_subset_ncard_eq h ((∏ i, d i)+1)
    exact Nat.not_succ_le_self _ (he ▸ bound T ht hf)
  exact ⟨hfin,bound S (Set.Subset.refl _) hfin⟩

#print axioms TruncExp
#print axioms truncFamily
#print axioms trunc_member
#print axioms outside_box
#print axioms bezout_open
#print axioms bezout_isolated

end
end MaisO51
