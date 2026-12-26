import MaisO51.ThomIntervals

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


abbrev BoxPoint := ↥(Icc (-1 : ℝ) 1)

theorem section_continuous {B : Type} [TopologicalSpace B] (P : B → ℝ[X])
    (r : B → BoxPoint)
    (hc : ∀ i : ℕ, Continuous fun z : B × BoxPoint =>
      (derivative^[i] (P z.1)).eval z.2.val)
    (hn : ∀ x, P x ≠ 0) (hr : ∀ x, (P x).eval (r x).val = 0)
    (hs : ∀ i : ℕ, ∀ x y, 0 ≤ (derivative^[i] (P x)).eval (r x).val *
      (derivative^[i] (P y)).eval (r y).val) : Continuous r := by
  let G := {z : B × BoxPoint | z.2 = r z.1}
  have hg : IsClosed G := by
    have eq : G = {z : B × BoxPoint | (P z.1).eval z.2.val = 0} ∩
        ⋂ (i : ℕ) (y : B), {z : B × BoxPoint |
          0 ≤ (derivative^[i] (P z.1)).eval z.2.val *
            (derivative^[i] (P y)).eval (r y).val} := by
      ext ⟨x,t⟩
      simp only [G,mem_setOf_eq,mem_inter_iff,mem_iInter]
      constructor
      · rintro rfl
        exact ⟨hr x, fun i y => hs i x y⟩
      · rintro ⟨ht,h⟩
        apply Subtype.ext
        apply thom_unique (hn x) ht (hr x)
        intro i
        exact mul_nonneg_iff.mp (h i x)
    rw [eq]
    exact (isClosed_eq (hc 0) continuous_const).inter (isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le continuous_const ((hc i).mul continuous_const))
  rw [continuous_iff_isClosed]
  intro s h
  have eq : r ⁻¹' s = Prod.fst '' (G ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · exact fun hx => ⟨(x,r x),⟨rfl,hx⟩,rfl⟩
    · rintro ⟨⟨y,t⟩,⟨ht,hs'⟩,he⟩
      change y = x at he
      change t = r y at ht
      subst y t
      exact hs'
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (hg.inter (h.preimage continuous_snd))

#print axioms BoxPoint
#print axioms section_continuous

end
end MaisO51
