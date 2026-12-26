import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dimension.Free

namespace MaisO51
noncomputable section
open MvPolynomial Module
variable {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι]
local notation "R" => MvPolynomial σ K

theorem locus_quotient [IsAlgClosed K] (J : Ideal R) (h : (zeroLocus J).Finite) :
    Module.Finite K (R ⧸ J) := by
  classical
  letI := h.fintype
  let q := Ideal.Quotient.mkₐ K J
  have hx (i : σ) : IsIntegral K (q (X i)) := by
    let f (a : zeroLocus J) := Polynomial.X - Polynomial.C (a.val i)
    let P := ∏ a, f a
    have hm : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ =>
      Polynomial.monic_X_sub_C _
    have hv : Polynomial.aeval (X i : R) P ∈ J.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical, mem_vanishingIdeal_iff]
      intro x hx
      simp only [P,f,map_prod,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
        algebraMap_eq,eval_X,eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨x,hx⟩ : zeroLocus J)) (sub_self _)
    obtain ⟨n,hn⟩ := hv
    refine ⟨P^n,hm.pow n,?_⟩
    change Polynomial.aeval (q (X i)) (P^n) = 0
    rw [Polynomial.aeval_algHom_apply, map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  haveI : Algebra.IsIntegral K (R ⧸ J) := by
    constructor
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsIntegral K (q p)
    induction p using MvPolynomial.induction_on with
    | C a => exact (isIntegral_algebraMap (A := R) (x := a)).map q
    | add a b u v => rw [map_add]; exact u.add v
    | mul_X a i u => rw [map_mul]; exact u.mul (hx i)
  exact Algebra.IsIntegral.finite


def jetShift (x : σ → K) : R →ₐ[K] R := aeval (fun i => X i + C (x i) : σ → R)

omit [Fintype σ] in
theorem jetShift_surj (x : σ → K) : Function.Surjective (jetShift x) := by
  have hi : (jetShift x).comp (jetShift (-x)) = AlgHom.id K R := by
    ext i : 1
    simp [jetShift]
  exact fun p => ⟨jetShift (-x) p, DFunLike.congr_fun hi p⟩

omit [Fintype σ] in
theorem jet_low (J : Ideal R) {x : σ → K} (hx : x ∈ zeroLocus J) (k : ℕ)
    (p : R) (hp : p ∈ J^k) : ∀ e ∈ (jetShift x p).support, k ≤ e.degree := by
  classical
  induction k generalizing p with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      intro e he
      obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
      rw [Finsupp.degree_add]
      apply Nat.add_le_add (ih a ha i hi)
      apply Nat.one_le_iff_ne_zero.mpr
      intro hj0
      rw [(Finsupp.degree_eq_zero_iff j).mp hj0,mem_support_iff] at hj
      apply hj
      change constantCoeff (jetShift x b) = 0
      have h : (constantCoeff : R →+* K).comp (jetShift x).toRingHom = eval x := by
        ext i <;> simp [jetShift]
      exact (DFunLike.congr_fun h b).trans (hx b hb)
    · intro a b u v
      rw [map_add]
      intro e he
      exact (Finset.mem_union.mp (support_add he)).elim (u e) (v e)

omit [Fintype σ] in
theorem jet_expand (J : Ideal R) [Module.Finite K (R ⧸ J)] :
    ∃ s : ℕ, ∃ b : Fin s → R, ∀ p : R, ∃ c : Fin s → K, p - ∑ i, c i • b i ∈ J := by
  let q := Ideal.Quotient.mkₐ K J
  let B := finBasis K (R ⧸ J)
  choose b hb using fun i => Ideal.Quotient.mk_surjective (B i)
  refine ⟨_, b, fun p => ⟨fun i => B.repr (q p) i, ?_⟩⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [map_sub,map_sum]
  simp_rw [map_smul,show ∀ i, q (b i) = B i from hb]
  exact sub_eq_zero.mpr (B.sum_repr _).symm

omit [Fintype σ] in
theorem jet_bound {V : Type} [AddCommGroup V] [Module K V] (f : ι → R)
    {s : ℕ} (b : Fin s → R)
    (hb : ∀ p : R, ∃ c : Fin s → K, p - ∑ i, c i • b i ∈ Ideal.span (Set.range f))
    (k : ℕ) (L : R →ₗ[K] V) (hs : Function.Surjective L)
    (hz : ∀ p ∈ Ideal.span (Set.range f) ^ k, L p = 0) :
    finrank K V ≤ s * k ^ Fintype.card ι := by
  classical
  let J := Ideal.span (Set.range f)
  let P (a : ι → ℕ) := ∏ i, f i ^ a i
  let w (t : Fin s × (ι → Fin k)) := L (b t.1 * P (fun i => t.2 i))
  let U := Submodule.span K (Set.range w)
  have step (l : ℕ) (a : ι → ℕ) (ha : ∀ i, a i + l ≤ k) (hm : P a ∈ J^(k-l))
      (p : R) : L (p * P a) ∈ U := by
    induction l generalizing a p with
    | zero =>
      simp only [Nat.sub_zero] at hm
      rw [hz _ (Ideal.mul_mem_left _ _ hm)]
      exact U.zero_mem
    | succ l ih =>
      obtain ⟨c,hc⟩ := hb p
      obtain ⟨d,hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
      rw [show p = (∑ i, c i • b i) + ∑ i, d i * f i by rw [hd,add_sub_cancel],
          add_mul,Finset.sum_mul,Finset.sum_mul,map_add,map_sum,map_sum]
      apply U.add_mem
      · apply U.sum_mem
        intro i _
        rw [smul_mul_assoc,map_smul]
        exact U.smul_mem _ (Submodule.subset_span ⟨(i,fun j => ⟨a j,by specialize ha j; omega⟩),rfl⟩)
      · apply U.sum_mem
        intro i _
        let a' (j : ι) := a j + if i = j then 1 else 0
        have e : P a' = f i * P a := by
          simp only [P,a',pow_add,Finset.prod_mul_distrib]
          simp [mul_comm]
        rw [mul_assoc,← e]
        apply ih a' (fun j => by specialize ha j; unfold a'; split <;> omega)
        have hl : l < k := by specialize ha i; omega
        rw [e,show k-l = k-(l+1)+1 by omega,pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self i)) hm
  have ht : U = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨p,rfl⟩ := hs v
    simpa [P] using step k 0 (by simp) (by simp [P]) p
  have h : finrank K U ≤ Fintype.card (Fin s × (ι → Fin k)) := finrank_range_le_card w
  rw [ht,finrank_top] at h
  simpa [Fintype.card_fun] using h

theorem finite_locus_dimension [IsAlgClosed K] (f : ι → R)
    (hf : (zeroLocus (Ideal.span (Set.range f))).Finite)
    (hne : (zeroLocus (Ideal.span (Set.range f))).Nonempty) :
    Fintype.card σ ≤ Fintype.card ι := by
  classical
  let J := Ideal.span (Set.range f)
  obtain ⟨x,hx⟩ := hne
  haveI := locus_quotient J hf
  obtain ⟨s,b,hb⟩ := jet_expand J
  let n := Fintype.card σ
  let m := Fintype.card ι
  let D := s * (n+1)^m + 1
  let k := n*D+1
  let E (i : σ → Fin D) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (i j).val)
  have hi : Function.Injective E := by
    intro i j hij
    funext a
    exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective hij) a)
  let L : R →ₗ[K] ((σ → Fin D) → K) :=
    LinearMap.pi fun i => (lcoeff K (E i)).comp (jetShift x).toLinearMap
  have hs : Function.Surjective L := by
    intro v
    obtain ⟨p,hp⟩ := jetShift_surj x (∑ i, monomial (E i) (v i))
    refine ⟨p,?_⟩
    funext i
    change coeff (E i) (jetShift x p) = _
    simp [hp,coeff_sum,coeff_monomial,hi.eq_iff]
  have hz (p : R) (hp : p ∈ J^k) : L p = 0 := by
    funext i
    change coeff (E i) (jetShift x p) = 0
    by_contra h
    have lo := jet_low J hx k p hp _ (mem_support_iff.mpr h)
    have hi' : (E i).degree ≤ n*D := by
      change (E i).sum (fun _ a => a) ≤ _
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => D)
        (fun j _ => (i j).isLt.le)).trans (by simp [n])
    exact (Nat.not_succ_le_self _ (lo.trans hi'))
  have h : D^n ≤ s*k^m := by
    simpa [finrank_fintype_fun_eq_card,Fintype.card_fun,n,m] using jet_bound f b hb k L hs hz
  by_contra! hh
  have hd : 0 < D := Nat.succ_pos _
  have h1 : k ≤ (n+1)*D := by unfold k; rw [add_mul,one_mul]; omega
  have h2 : D^m*D ≤ s*((n+1)*D)^m := by
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right hd hh).trans (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)))
  rw [mul_pow,← mul_assoc, mul_comm (D^m)] at h2
  exact (Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right h2 (pow_pos hd _)))

#print axioms locus_quotient
#print axioms jetShift
#print axioms jetShift_surj
#print axioms jet_low
#print axioms jet_expand
#print axioms jet_bound
#print axioms finite_locus_dimension

end
end MaisO51
