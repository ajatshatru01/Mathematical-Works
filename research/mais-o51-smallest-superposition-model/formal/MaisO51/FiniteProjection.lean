import MaisO51.ProjectionStep

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {R : Type} [CommRing R]

theorem projection_bound (d : ℕ) (F : Set R[X]) (hf : F.Finite)
    (hb : ∀ q ∈ F, q.natDegree ≤ d) : Projectable F := by
  induction d generalizing F with
  | zero => exact constant_projection hf hb
  | succ d ih =>
    suffices ∀ L : Set R[X], L.Finite → (∀ q ∈ L, q.natDegree ≤ d) → Projectable (F ∪ L) by
      simpa using this ∅ finite_empty (by simp)
    induction F, hf using Set.Finite.induction_on with
    | empty =>
      intro L hL hl
      simpa using ih L hL hl
    | @insert p H _ hH inner =>
      intro L hL hl
      have hh : ∀ q ∈ H, q.natDegree ≤ d+1 := fun q hq => hb q (Or.inr hq)
      have ph := hb p (Or.inl rfl)
      by_cases hp : p.natDegree ≤ d
      · have low : ∀ q ∈ insert p L, q.natDegree ≤ d := by
          rintro q (rfl|hq)
          · exact hp
          · exact hl q hq
        rw [insert_union,← union_insert]
        exact inner hh _ (hL.insert p) low
      have pos : 0 < p.natDegree := by omega
      have bound : ∀ q ∈ insert p H ∪ L, q.natDegree ≤ d+1 := by
        rintro q (hq|hq)
        · exact hb q hq
        · exact Nat.le_succ_of_le (hl q hq)
      obtain ⟨D,hD,bd,hd⟩ := derivative_rows ((hH.insert p).union hL) bound
      let U := H ∪ (L ∪ D)
      have hu : U.Finite := hH.union (hL.union hD)
      have bu : ∀ q ∈ U, q.natDegree ≤ d+1 := by
        rintro q (hq|hq|hq)
        · exact hh q hq
        · exact Nat.le_succ_of_le (hl q hq)
        · exact Nat.le_succ_of_le (bd q hq)
      have du : ∀ q ∈ insert p U, derivative q ∈ U := by
        intro q hq
        exact Or.inr (Or.inr (hd q (by unfold U at hq; simpa only [union_assoc,insert_union] using hq)))
      obtain ⟨J,hJ,bj,ha⟩ := family_branches p hu bu
      let V := insert p.eraseLead ((L ∪ D) ∪ J)
      have bv : ∀ q ∈ V, q.natDegree ≤ d := by
        rintro q (rfl|(hq|hq)|hq)
        · have := erase_drop pos; omega
        · exact hl q hq
        · exact bd q hq
        · exact Nat.le_of_lt_succ (bj q hq)
      have hv := inner hh V (((hL.union hD).union hJ).insert _) bv
      apply project_subset (G := insert p U)
      · intro q h
        rcases h with (h|h)|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      refine project_step hu (fun q hq => du q (Or.inr hq)) pos (du _ (Or.inl rfl)) hv
        (by intro q h; rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))) (Or.inr (Or.inl rfl)) ?_
      intro q hq x y t u hs hn hx hy hm
      exact ha q hq x y t u hs hn hx hy (fun r hr => hm r (Or.inr (Or.inr (Or.inr hr))))

theorem finite_projection (F : Set R[X]) (hf : F.Finite) : Projectable F := by
  obtain ⟨d,hd⟩ := (hf.image natDegree).bddAbove
  exact projection_bound d F hf (fun q hq => hd ⟨q,hq,rfl⟩)

#print axioms projection_bound
#print axioms finite_projection

end
end MaisO51
