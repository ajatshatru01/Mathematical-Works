import MaisO51.ProjectionData

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {R : Type} [CommRing R] {F G : Set R[X]} {p : R[X]}

theorem project_step (hf : F.Finite) (hd : ∀ q ∈ F, derivative q ∈ F)
    (hp : 0 < p.natDegree) (hdp : derivative p ∈ F)
    (hg : Projectable G) (hfg : F ⊆ G) (he : p.eraseLead ∈ G)
    (ha : ∀ q ∈ F, Auxiliary p q G) : Projectable (insert p F) := by
  obtain ⟨A,hA,ac⟩ := hg
  obtain ⟨B,hB,bc⟩ := coefficient_tests hf
  refine ⟨insert p.leadingCoeff (insert (p.eval (-1)) (insert (p.eval 1) (A ∪ B))),
    (((hA.union hB).insert _).insert _).insert _,?_⟩
  intro x y h
  have hl : x p.leadingCoeff = 0 ↔ y p.leadingCoeff = 0 := sign_zero (h _ (Or.inl rfl))
  have h₁ : SignMatch (x (p.eval (-1))) (y (p.eval (-1))) := h _ (Or.inr (Or.inl rfl))
  have h₂ : SignMatch (x (p.eval 1)) (y (p.eval 1)) := h _ (Or.inr (Or.inr (Or.inl rfl)))
  have hc := ac x y (fun c hc => h c (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
  have hs := bc x y (fun c hc => h c (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
  have sub : specRow '' F ⊆ specRow '' G := image_mono hfg
  rw [image_insert_eq]
  by_cases hz : x p.leadingCoeff = 0
  · intro t ht
    obtain ⟨u,hu,m⟩ := hc t ht
    refine ⟨u,hu,m.1,m.2.1,?_⟩
    rintro f (rfl|hf')
    · have e := m.2.2 _ ⟨p.eraseLead,he,rfl⟩
      rwa [erase_specialize hz,erase_specialize (hl.mp hz)] at e
    · exact m.2.2 _ (sub hf')
  have hn : (specRow p x).natDegree ≠ 0 := by
    intro h'
    have eq := coeff_eq_zero_of_natDegree_lt (show (specRow p x).natDegree < p.natDegree by omega)
    rw [specRow,coeff_map] at eq
    exact hz eq
  refine extend_row (hf.image _) (diff_image hd y) ?_ hn ?_ ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    exact same_zero (hs q hq)
  · exact ⟨_,⟨_,hdp,rfl⟩,(derivative_map p x).symm⟩
  · intro t ht
    obtain ⟨u,hu,m⟩ := hc t ht
    exact ⟨u,hu,match_subset m sub⟩
  intro t ht w
  obtain ⟨u,hu,m⟩ := hc t ht
  refine ⟨u,hu,match_subset m sub,?_⟩
  rcases w with h'|h'|⟨_,⟨q,hq,rfl⟩,hne,hz'⟩
  · have e := (sign_zero m.1).mp (by linarith)
    rw [show t = x (-1) by simpa using h',show u = y (-1) by simp; linarith,
      eval_endpoint,eval_endpoint]
    exact h₁
  · have e := (sign_zero m.2.1).mp (by linarith)
    rw [show t = x 1 by simpa using h',show u = y 1 by simp; linarith,
      eval_endpoint,eval_endpoint]
    exact h₂
  · exact ha q hq x y t u (hs q hq) hne hz'
      ((sign_zero (m.2.2 _ ⟨q,hfg hq,rfl⟩)).mp hz') (fun r hr => m.2.2 _ ⟨r,hr,rfl⟩)

#print axioms project_step

end
end MaisO51
