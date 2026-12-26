import MaisO51.OrbitRecovery

/-! Cardinalities conditional on finiteness of the winning representatives. -/
namespace MaisO51
noncomputable section

variable {p : Parameters} {u : ℝ}

theorem axis_label_count (p : Parameters) : (axisLabels p).ncard = AxisCount p := by
  classical
  by_cases hm : MinimumAt p (axisValue p.S p.I)
  · rcases lt_trichotomy p.I 1 with h | h | h
    · have e : axisLabels p = {false} := by
        ext j
        cases j <;> simp [axisLabels,hm,h.le,not_le.mpr h]
      simp [e,AxisCount,hm,h.ne]
    · have e : axisLabels p = Set.univ := by
        ext j
        cases j <;> simp [axisLabels,hm,h.le,h.ge]
      rw [e,Set.ncard_univ,Nat.card_eq_fintype_card]
      simp only [AxisCount,if_pos hm,if_pos h,Fintype.card_bool]
    · have e : axisLabels p = {true} := by
        ext j
        cases j <;> simp [axisLabels,hm,h.le,not_le.mpr h]
      simp [e,AxisCount,hm,h.ne']
  · have e : axisLabels p = ∅ := by ext j; simp [axisLabels,hm]
    simp [e,AxisCount,hm]

theorem axis_count_le_two (p : Parameters) : AxisCount p ≤ 2 := by
  unfold AxisCount
  split_ifs <;> decide

theorem winner_finite_iff (hp : Admissible p) :
    (winners p).Finite ↔ (representatives p).Finite := by
  constructor
  · exact fun h => h.subset fun _ hy => hy.1
  · intro hf
    letI := hf.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (winnerEquiv hp))

theorem root_finite_iff (hp : Admissible p) (hu : Selected p u) :
    (rootSet p u).Finite ↔ (representatives p).Finite := by
  rw [← Set.finite_coe_iff,← Set.finite_coe_iff]
  exact ⟨fun _ => Finite.of_equiv _ (rootRepEquiv hp hu),
    fun _ => Finite.of_equiv _ (rootRepEquiv hp hu).symm⟩

theorem root_count (hp : Admissible p) (hu : Selected p u) :
    (rootSet p u).ncard = (representatives p).ncard := by
  rw [← Set.Nat.card_coe_set_eq,← Set.Nat.card_coe_set_eq]
  exact Nat.card_congr (rootRepEquiv hp hu)

theorem winner_count (hp : Admissible p) (hf : (representatives p).Finite) :
    (winners p).ncard = 2 * ((representatives p).ncard + AxisCount p) := by
  letI := hf.to_subtype
  rw [← Set.Nat.card_coe_set_eq,← Nat.card_congr (winnerEquiv hp),Nat.card_prod]
  unfold OrbitKey
  rw [Nat.card_sum,Set.Nat.card_coe_set_eq,Set.Nat.card_coe_set_eq,axis_label_count,
    Nat.card_eq_fintype_card,Fintype.card_bool]

theorem system_count (hp : Admissible p) (hu : SystemSelected p u)
    (hf : (rootSet p u).Finite) :
    (winners p).Finite ∧ (winners p).ncard =
      2 * ((rootSet p u).ncard + (if u = axisValue p.S p.I then (if p.I = 1 then 2 else 1) else 0)) := by
  have hs := (system_selected_iff hp).mp hu
  have hr := (root_finite_iff hp hs).mp hf
  refine ⟨(winner_finite_iff hp).mpr hr,?_⟩
  have hm : MinimumAt p (axisValue p.S p.I) ↔ u = axisValue p.S p.I :=
    ⟨fun h => (minimum_value_unique hp).unique ((system_minimum hp).mp hu) h,
      fun e => e ▸ (system_minimum hp).mp hu⟩
  rw [winner_count hp hr,root_count hp hs]
  simp only [AxisCount,hm]

def CandidateFormula : Prop :=
  HasFormula (n := 8) (fun x =>
    let p : Parameters := ⟨x 0, x 1, x 2⟩
    let z : Config := ⟨x 3, x 4, x 5, x 6⟩
    Admissible p ∧ Candidate p z ∧ loss p z = x 7)

theorem candidate_target_iff : CandidateTarget ↔ CandidateFormula :=
  ⟨fun h => h.1,fun h => ⟨h,fun _ hp => selection_and_recovery hp⟩⟩

theorem winner_target_iff : WinnerTarget ↔ CandidateFormula ∧
    ∀ p, Admissible p → (representatives p).Finite ∧ (representatives p).ncard ≤ 640 := by
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨candidate_target_iff.mp hc,fun p hp => ?_⟩
    obtain ⟨_,_,hf,_,hb,_⟩ := h p hp
    exact ⟨hf,hb⟩
  · rintro ⟨hc,h⟩
    refine ⟨candidate_target_iff.mpr hc,fun p hp => ?_⟩
    obtain ⟨hf,hb⟩ := h p hp
    have he := winner_count hp hf
    refine ⟨minimum_value_unique hp,(winner_finite_iff hp).mpr hf,hf,
      fun _ hw hz => winner_structure hp hw hz,hb,he,?_⟩
    have := axis_count_le_two p
    omega

#print axioms axis_label_count
#print axioms axis_count_le_two
#print axioms winner_finite_iff
#print axioms root_finite_iff
#print axioms root_count
#print axioms winner_count
#print axioms system_count
#print axioms CandidateFormula
#print axioms candidate_target_iff
#print axioms winner_target_iff

end
end MaisO51
