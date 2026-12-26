import MaisO51.Systems

/-! Value selection and exhaustive physical recovery without a finiteness hypothesis. -/
namespace MaisO51
noncomputable section

variable {p : Parameters} {u v : ℝ} {z : Config} {x : SignedPoint}

/-- Union over the listed systems. The chamber index is a witness, not part of the point. -/
def RootAt (p : Parameters) (x : SignedPoint) (u : ℝ) : Prop :=
  ∃ i ∈ systems, ∃ y, SystemRoot p i y u ∧ sheetPoint (systemSign i) y = x

def rootSet (p : Parameters) (u : ℝ) : Set SignedPoint := {x | RootAt p x u}

def SystemSelected (p : Parameters) (u : ℝ) : Prop :=
  u ≤ axisValue p.S p.I ∧
  (u = axisValue p.S p.I ∨ ∃ x, RootAt p x u) ∧
  ¬ ∃ y h, RootAt p y h ∧ h < u

theorem root_valid (h : RootAt p x u) : ChartValid x := by
  obtain ⟨i,_,y,hr,rfl⟩ := h
  exact hr.1

theorem covered_root : Covered p z u ↔ ∃ x, RootAt p x u ∧ SameOrbit (chartMap x) z := by
  constructor
  · rintro ⟨i,hi,y,hr,ho⟩
    exact ⟨_,⟨i,hi,y,hr,rfl⟩,ho⟩
  · rintro ⟨_,⟨i,hi,y,hr,rfl⟩,ho⟩
    exact ⟨i,hi,y,hr,ho⟩

theorem root_iff_candidate (hp : Admissible p) :
    (∃ x, RootAt p x u) ↔ ∃ z, Candidate p z ∧ loss p z = u := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨chartMap x,(covered_iff hp).mp (covered_root.mpr ⟨x,hx,Or.inl rfl⟩)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,_⟩ := covered_root.mp ((covered_iff hp).mpr hz)
    exact ⟨x,hx⟩

theorem system_selected_iff (hp : Admissible p) : SystemSelected p u ↔ Selected p u := by
  unfold SystemSelected Selected
  rw [root_iff_candidate hp]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hn y hy
    exact le_of_not_gt fun h => hn (by
      obtain ⟨x,hx⟩ := (root_iff_candidate hp).mpr ⟨y,hy,rfl⟩
      exact ⟨x,_,hx,h⟩)
  · rintro h ⟨y,v,hy,lt⟩
    obtain ⟨z,hz,he⟩ := (root_iff_candidate hp).mp ⟨y,hy⟩
    exact (not_lt.mpr ((h z hz).trans_eq he)) lt

theorem winner_at_value (hm : MinimumAt p u) : Winner p z ↔ loss p z = u := by
  obtain ⟨w,hw,rfl⟩ := hm
  constructor
  · exact fun hz => le_antisymm (hz w) (hw z)
  · exact fun h y => h.trans_le (hw y)

theorem axis_winner_value (hp : Admissible p) (hw : Winner p z) (ha : Axis z) :
    loss p z = axisValue p.S p.I :=
  le_antisymm (winner_sublevel hp hw) (axis_lower hp z ha)

theorem selected_minimum (hp : Admissible p) : Selected p u ↔ MinimumAt p u := by
  constructor
  · rintro ⟨hu,hw,hmin⟩
    have witness : ∃ z, loss p z = u := by
      rcases hw with he | ⟨z,_,he⟩
      · obtain ⟨z,hz⟩ := axis_family_exists p.S p.I
        exact ⟨z,(axis_family_value hp z hz).2.trans he.symm⟩
      · exact ⟨z,he⟩
    obtain ⟨z,hz⟩ := witness
    obtain ⟨w,hw⟩ := winner_exists hp
    have hle : u ≤ loss p w := by
      by_cases ha : Axis w
      · exact hu.trans (axis_lower hp w ha)
      · exact hmin w (winner_candidate hp ha hw)
    exact ⟨z,fun y => hz.trans_le (hle.trans (hw y)),hz⟩
  · rintro ⟨z,hw,rfl⟩
    refine ⟨winner_sublevel hp hw,?_,fun y _ => hw y⟩
    by_cases ha : Axis z
    · exact Or.inl (axis_winner_value hp hw ha)
    · exact Or.inr ⟨z,winner_candidate hp ha hw,rfl⟩

theorem system_minimum (hp : Admissible p) : SystemSelected p u ↔ MinimumAt p u :=
  (system_selected_iff hp).trans (selected_minimum hp)

theorem selected_unique (hp : Admissible p) : ∃! u, Selected p u := by
  simp_rw [selected_minimum hp]
  exact minimum_value_unique hp

theorem system_selected_unique (hp : Admissible p) : ∃! u, SystemSelected p u := by
  simp_rw [system_minimum hp]
  exact minimum_value_unique hp

theorem recover_winner (hp : Admissible p) (hu : Selected p u) (z : Config) :
    Winner p z ↔ (Candidate p z ∧ loss p z = u) ∨
      (u = axisValue p.S p.I ∧ axisFamily p.S p.I z) := by
  have h := winner_at_value (z := z) ((selected_minimum hp).mp hu)
  constructor
  · intro hw
    by_cases ha : Axis z
    · have e := axis_winner_value hp hw ha
      exact Or.inr ⟨(h.mp hw).symm.trans e,(axis_family_exact hp z).mpr ⟨ha,e⟩⟩
    · exact Or.inl ⟨winner_candidate hp ha hw,h.mp hw⟩
  · rintro (⟨_,e⟩ | ⟨e,ha⟩)
    · exact h.mpr e
    · exact h.mpr ((axis_family_value hp z ha).2.trans e.symm)

theorem recover_systems (hp : Admissible p) (hu : SystemSelected p u) (z : Config) :
    Winner p z ↔ (∃ x ∈ rootSet p u, SameOrbit (chartMap x) z) ∨
      (u = axisValue p.S p.I ∧ axisFamily p.S p.I z) := by
  rw [recover_winner hp ((system_selected_iff hp).mp hu),← covered_iff hp,covered_root]
  rfl

theorem selected_off_axis (hp : Admissible p) (hu : Selected p u) :
    Winner p z ∧ ¬ Axis z ↔ RootAt p (chartCoords z) u := by
  constructor
  · rintro ⟨hw,hz⟩
    have he := (winner_at_value ((selected_minimum hp).mp hu)).mp hw
    obtain ⟨x,hx,ho⟩ := covered_root.mp
      ((covered_iff hp).mpr ⟨winner_candidate hp hz hw,he⟩)
    rwa [(chart_unique x (root_valid hx) z).mp ho]
  · intro hr
    have hz := (chart_valid_iff z).mp (root_valid hr)
    have hc := covered_root.mpr ⟨_,hr,chart_orbit z hz⟩
    exact ⟨(recover_winner hp hu z).mpr (Or.inl ((covered_iff hp).mp hc)),hz⟩

theorem selected_axis (hp : Admissible p) (hu : Selected p u) :
    Winner p z ∧ Axis z ↔ u = axisValue p.S p.I ∧ axisFamily p.S p.I z := by
  constructor
  · rintro ⟨hw,ha⟩
    rcases (recover_winner hp hu z).mp hw with ⟨hc,_⟩ | h
    · exact False.elim (hc.1 ha)
    · exact h
  · exact fun h => ⟨(recover_winner hp hu z).mpr (.inr h),(axis_family_value hp z h.2).1⟩

theorem axis_occurs (hp : Admissible p) (hu : Selected p u) :
    (∃ z, Winner p z ∧ Axis z) ↔ u = axisValue p.S p.I := by
  constructor
  · rintro ⟨_,hz⟩
    exact ((selected_axis hp hu).mp hz).1
  · intro h
    obtain ⟨z,hz⟩ := axis_family_exists p.S p.I
    exact ⟨z,(selected_axis hp hu).mpr ⟨h,hz⟩⟩

theorem root_wins (hp : Admissible p) (hu : Selected p u) (h : RootAt p x u) :
    Representative p (chartMap x) := by
  obtain ⟨hw,ha⟩ := (selected_off_axis hp hu).mpr
    (show RootAt p (chartCoords (chartMap x)) u by rwa [coords_after_map x (root_valid h)])
  exact ⟨hw,ha,(chart_range x (root_valid h)).2⟩

theorem off_axis_occurs (hp : Admissible p) (hu : Selected p u) :
    (∃ z, Winner p z ∧ ¬ Axis z) ↔ (rootSet p u).Nonempty := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨chartCoords z,(selected_off_axis hp hu).mp hz⟩
  · rintro ⟨x,hx⟩
    have h := root_wins hp hu hx
    exact ⟨_,h.1,h.2.1⟩

theorem coexistence_iff (hp : Admissible p) (hu : Selected p u) :
    Coexistence p ↔ u = axisValue p.S p.I ∧ (rootSet p u).Nonempty :=
  and_congr (axis_occurs hp hu) (off_axis_occurs hp hu)

theorem superposition_iff (hp : Admissible p) (hu : Selected p u) :
    Superposition p ↔ u < axisValue p.S p.I := by
  rw [Superposition,axis_occurs hp hu]
  exact ⟨fun h => hu.1.lt_of_ne h,fun h => h.ne⟩

theorem selection_and_recovery (hp : Admissible p) :
    (∀ u, Selected p u ↔ MinimumAt p u) ∧
    ∀ u, Selected p u → ∀ z, Winner p z ↔
      (Candidate p z ∧ loss p z = u) ∨ (u = axisValue p.S p.I ∧ axisFamily p.S p.I z) :=
  ⟨fun _ => selected_minimum hp,fun _ hu => recover_winner hp hu⟩

#print axioms RootAt
#print axioms rootSet
#print axioms SystemSelected
#print axioms root_valid
#print axioms covered_root
#print axioms root_iff_candidate
#print axioms system_selected_iff
#print axioms winner_at_value
#print axioms axis_winner_value
#print axioms selected_minimum
#print axioms system_minimum
#print axioms selected_unique
#print axioms system_selected_unique
#print axioms recover_winner
#print axioms recover_systems
#print axioms selected_off_axis
#print axioms selected_axis
#print axioms axis_occurs
#print axioms root_wins
#print axioms off_axis_occurs
#print axioms coexistence_iff
#print axioms superposition_iff
#print axioms selection_and_recovery

end
end MaisO51
