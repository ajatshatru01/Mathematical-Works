import MaisO51.RowTransfer
import MaisO51.PositiveRemainder

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {R : Type} [CommRing R] {x y : R →+* ℝ} {p q : R[X]}

def SameSupport (q : R[X]) (x y : R →+* ℝ) : Prop :=
  ∀ i, x (q.coeff i) = 0 ↔ y (q.coeff i) = 0

theorem same_zero (h : SameSupport q x y) : specRow q x = 0 ↔ specRow q y = 0 := by
  rw [Polynomial.ext_iff,Polynomial.ext_iff]
  simp only [specRow,coeff_map,coeff_zero,h _]

theorem same_erase (h : SameSupport q x y) : SameSupport q.eraseLead x y := by
  intro i
  rw [eraseLead_coeff]
  split
  · simp
  · exact h i

def Auxiliary (p q : R[X]) (J : Set R[X]) : Prop :=
  ∀ (x y : R →+* ℝ) (t u : ℝ), SameSupport q x y → specRow q x ≠ 0 →
    (specRow q x).eval t = 0 → (specRow q y).eval u = 0 →
    (∀ r ∈ J, SignMatch ((specRow r x).eval t) ((specRow r y).eval u)) →
    SignMatch ((specRow p x).eval t) ((specRow p y).eval u)

theorem remainder_branches (p q : R[X]) :
    ∃ J : Set R[X], J.Finite ∧ (∀ r ∈ J, r.natDegree < q.natDegree) ∧ Auxiliary p q J := by
  by_cases hq : 0 < q.natDegree
  · obtain ⟨r,hr,he⟩ := positive_remainder p q hq
    obtain ⟨J,hJ,hb,ha⟩ := remainder_branches p q.eraseLead
    refine ⟨insert r J,hJ.insert _,?_,?_⟩
    · rintro f (rfl|h)
      · exact hr
      · exact (hb f h).trans (erase_drop hq)
    intro x y t u hs hn hx hy hm
    have hl : x q.leadingCoeff = 0 ↔ y q.leadingCoeff = 0 := hs _
    by_cases h : x q.leadingCoeff = 0
    · apply ha x y t u (same_erase hs)
      · rwa [erase_specialize h]
      · rwa [erase_specialize h]
      · rwa [erase_specialize (hl.mp h)]
      · exact fun f hf => hm f (Or.inr hf)
    exact sign_trans (he x t h hx) (sign_trans (hm r (Or.inl rfl))
      (sign_symm (he y u (mt hl.mpr h) hy)))
  · refine ⟨∅,finite_empty,by simp,?_⟩
    intro x y t u _ hn hx
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hq)
    rw [eq] at hn hx
    simp only [specRow,map_C,eval_C] at hn hx
    exact (hn (by rw [hx,map_zero])).elim
termination_by q.natDegree
decreasing_by exact erase_drop hq

theorem family_branches (p : R[X]) {F : Set R[X]} (hF : F.Finite) {d : ℕ}
    (hb : ∀ q ∈ F, q.natDegree ≤ d) :
    ∃ J : Set R[X], J.Finite ∧ (∀ r ∈ J, r.natDegree < d) ∧ ∀ q ∈ F, Auxiliary p q J := by
  choose A hf hd ha using remainder_branches p
  refine ⟨⋃ q ∈ F, A q,hF.biUnion (fun q _ => hf q),?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp hr
    exact (hd q r h).trans_le (hb q hq)
  · intro q hq x y t u hs hn hx hy hm
    exact ha q x y t u hs hn hx hy (fun r hr => hm r (mem_iUnion₂.mpr ⟨q,hq,hr⟩))

#print axioms SameSupport
#print axioms same_zero
#print axioms same_erase
#print axioms Auxiliary
#print axioms remainder_branches
#print axioms family_branches

end
end MaisO51
