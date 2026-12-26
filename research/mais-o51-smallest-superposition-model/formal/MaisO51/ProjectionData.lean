import MaisO51.RemainderBranches

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {R : Type} [CommRing R] {F : Set R[X]} {x y : R →+* ℝ}

def Agree (E : Set R) (x y : R →+* ℝ) : Prop := ∀ c ∈ E, SignMatch (x c) (y c)

def Projectable (F : Set R[X]) : Prop :=
  ∃ E : Set R, E.Finite ∧ ∀ x y, Agree E x y → SignCovered (specRow '' F) x y

theorem coefficient_tests (hf : F.Finite) :
    ∃ E : Set R, E.Finite ∧ ∀ x y, Agree E x y → ∀ q ∈ F, SameSupport q x y := by
  refine ⟨⋃ q ∈ F, q.coeff '' (q.support : Set ℕ),
    hf.biUnion (fun q _ => q.support.finite_toSet.image _),?_⟩
  intro x y h q hq i
  by_cases hi : i ∈ q.support
  · exact sign_zero (h _ (mem_iUnion₂.mpr ⟨q,hq,i,hi,rfl⟩))
  · rw [not_mem_support_iff.mp hi,map_zero,map_zero]

theorem derivative_rows (hf : F.Finite) {d : ℕ} (hb : ∀ q ∈ F, q.natDegree ≤ d+1) :
    ∃ D : Set R[X], D.Finite ∧ (∀ q ∈ D, q.natDegree ≤ d) ∧
      ∀ q ∈ F ∪ D, derivative q ∈ D := by
  let D := ⋃ q ∈ F, (fun i : ℕ => derivative^[i+1] q) '' Iic (d+1)
  refine ⟨D,hf.biUnion (fun q _ => (finite_Iic _).image _),?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,i,_,rfl⟩ := mem_iUnion₂.mp hr
    exact (natDegree_iterate_derivative q (i+1)).trans (by have := hb q hq; omega)
  · rintro r (hr|hr)
    · exact mem_iUnion₂.mpr ⟨r,hr,0,Nat.zero_le _,rfl⟩
    obtain ⟨q,hq,i,hi,rfl⟩ := mem_iUnion₂.mp hr
    apply mem_iUnion₂.mpr
    refine ⟨q,hq,?_⟩
    by_cases h : i+1 ≤ d+1
    · exact ⟨i+1,h,Function.iterate_succ_apply' derivative _ q⟩
    · have he := iterate_derivative_eq_zero (p:=q) (x:=i+1) ((hb q hq).trans_lt (lt_of_not_ge h))
      refine ⟨d+1,mem_Iic.mpr le_rfl,?_⟩
      simp only [he,map_zero,iterate_derivative_eq_zero (Nat.lt_succ_of_le (hb q hq))]

theorem diff_image (hd : ∀ q ∈ F, derivative q ∈ F) (y : R →+* ℝ) :
    DiffClosed (fibreRows (specRow '' F) y) := by
  rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
  exact ⟨_,⟨_,hd q hq,rfl⟩, (derivative_map q y).symm⟩

theorem match_subset {A C : Set (PolyRow (R →+* ℝ))} {t u : ℝ}
    (h : MatchAt C x y t u) (hs : A ⊆ C) : MatchAt A x y t u :=
  ⟨h.1,h.2.1,fun f hf => h.2.2 f (hs hf)⟩

theorem constant_projection (hf : F.Finite) (hb : ∀ q ∈ F, q.natDegree ≤ 0) :
    Projectable F := by
  refine ⟨(fun q : R[X] => q.coeff 0) '' F,hf.image _,?_⟩
  intro x y h t ht
  refine ⟨t,ht,sign_same _,sign_same _,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hb q hq))
  have hh : SignMatch (x (q.coeff 0)) (y (q.coeff 0)) := h _ ⟨q,hq,rfl⟩
  change SignMatch ((specRow q x).eval t) ((specRow q y).eval t)
  rw [e]
  simpa only [specRow,map_C,eval_C] using hh

theorem project_subset {G : Set R[X]} (h : F ⊆ G) (hg : Projectable G) : Projectable F := by
  obtain ⟨E,hE,he⟩ := hg
  refine ⟨E,hE,fun x y a t ht => ?_⟩
  obtain ⟨u,hu,hm⟩ := he x y a t ht
  exact ⟨u,hu,match_subset hm (image_mono h)⟩

theorem eval_endpoint (p : R[X]) (x : R →+* ℝ) (c : R) :
    (specRow p x).eval (x c) = x (p.eval c) := by
  rw [specRow,eval_map,eval₂_at_apply]

#print axioms Agree
#print axioms Projectable
#print axioms coefficient_tests
#print axioms derivative_rows
#print axioms diff_image
#print axioms match_subset
#print axioms constant_projection
#print axioms project_subset
#print axioms eval_endpoint

end
end MaisO51
