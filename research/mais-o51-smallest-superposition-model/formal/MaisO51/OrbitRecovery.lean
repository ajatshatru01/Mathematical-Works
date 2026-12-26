import MaisO51.Selection
import MaisO51.OrderedCharts

/-! Choosing one base point per orbit, including both eligible axes at equal importance. -/
namespace MaisO51
noncomputable section

variable {p : Parameters} {u : ℝ} {z : Config}

theorem orbit_value (p : Parameters) {x y : Config} (h : SameOrbit x y) :
    loss p y = loss p x := by
  rcases h with rfl | rfl
  · rfl
  · exact loss_flip _ _

theorem unique_representative (hw : Winner p z) (hz : ¬ Axis z) :
    ∃! y, Representative p y ∧ SameOrbit y z := by
  have ho := chart_orbit z hz
  have hr := chart_range _ ((chart_valid_iff z).mpr hz)
  refine ⟨_,⟨⟨fun y => (orbit_value p ho).symm.trans_le (hw y),hr⟩,ho⟩,?_⟩
  rintro y ⟨hy,h⟩
  have e : chartCoords z = chartCoords y := by
    rcases h with rfl | rfl
    · rfl
    · exact coords_flip _
  rw [e,map_after_coords y hy.2.2]

theorem winner_structure (hp : Admissible p) (hw : Winner p z) (hz : ¬ Axis z) :
    z.w₁ * z.w₂ < 0 ∧ 0 < z.b₁ ∧ 0 < z.b₂ ∧
    (|z.w₁| = |z.w₂| → p.I = 1) ∧ ∃! y, Representative p y ∧ SameOrbit y z := by
  obtain ⟨b,d,h⟩ := winner_bias_positive hp hw hz
  exact ⟨winner_sign hp hw hz,b,d,fun he => (h he).2,unique_representative hw hz⟩

def rootRepEquiv (hp : Admissible p) (hu : Selected p u) :
    ↥(rootSet p u) ≃ ↥(representatives p) where
  toFun x := ⟨chartMap x.val,root_wins hp hu x.property⟩
  invFun y := ⟨chartCoords y.val,(selected_off_axis hp hu).mp ⟨y.property.1,y.property.2.1⟩⟩
  left_inv x := Subtype.ext (coords_after_map _ (root_valid x.property))
  right_inv y := Subtype.ext (map_after_coords _ y.property.2.2)

theorem unique_lift {x y : SignedPoint} (hx : RootAt p x u) (hy : RootAt p y u)
    (h : SameOrbit (chartMap x) z) (k : SameOrbit (chartMap y) z) : x = y :=
  ((chart_unique _ (root_valid hx) _).mp h).symm.trans ((chart_unique _ (root_valid hy) _).mp k)

theorem nonaxis_tie_iff (hp : Admissible p) (hu : Selected p u) :
    NonaxisTie p ↔ ∃ x ∈ rootSet p u, ∃ y ∈ rootSet p u, x ≠ y := by
  constructor
  · rintro ⟨x,y,hx,hy,ne⟩
    refine ⟨chartCoords x,(selected_off_axis hp hu).mp ⟨hx.1,hx.2.1⟩,
      chartCoords y,(selected_off_axis hp hu).mp ⟨hy.1,hy.2.1⟩,fun he => ne ?_⟩
    exact (map_after_coords x hx.2.2).symm.trans
      ((congrArg chartMap he).trans (map_after_coords y hy.2.2))
  · rintro ⟨x,hx,y,hy,ne⟩
    exact ⟨_,_,root_wins hp hu hx,root_wins hp hu hy,fun he =>
      ne (unique_lift hx hy (.inl he.symm) (.inl rfl))⟩

theorem swap_winner_distinct (hp : Admissible p) (hi : p.I = 1) (hw : Winner p z)
    (hne : |z.w₁| ≠ |z.w₂|) :
    Winner p (exchangeFeatures z) ∧ ¬ SameOrbit z (exchangeFeatures z) := by
  have hd : dual p = p := by cases p; simp_all [dual]
  have he := loss_exchange p hp.1 z
  rw [hi,one_mul,hd] at he
  refine ⟨fun y => he.symm.trans_le (hw y),?_⟩
  rintro (h | h) <;> apply hne.symm <;>
    simpa [exchangeFeatures,flipWeights] using congrArg (fun y : Config => |y.w₁|) h

def axisLabels (p : Parameters) : Set Bool :=
  {j | MinimumAt p (axisValue p.S p.I) ∧ (if j then 1 ≤ p.I else p.I ≤ 1)}

def axisBase (p : Parameters) (j : Bool) : Config :=
  if j then ⟨0,1,muVal p.S,0⟩ else ⟨1,0,0,muVal p.S⟩

theorem axis_covered (hp : Admissible p) :
    Winner p z ∧ Axis z ↔ ∃ j ∈ axisLabels p, SameOrbit (axisBase p j) z := by
  constructor
  · rintro ⟨hw,ha⟩
    have he := axis_winner_value hp hw ha
    have hm : MinimumAt p (axisValue p.S p.I) := ⟨z,hw,he⟩
    rcases (axis_family_exact hp z).mpr ⟨ha,he⟩ with h | h
    · exact ⟨false,⟨hm,h.1⟩,h.2⟩
    · exact ⟨true,⟨hm,h.1⟩,h.2⟩
  · rintro ⟨j,⟨hm,hj⟩,ho⟩
    have hf : axisFamily p.S p.I z := by
      cases j
      · exact .inl ⟨hj,ho⟩
      · exact .inr ⟨hj,ho⟩
    obtain ⟨ha,he⟩ := axis_family_value hp z hf
    exact ⟨(winner_at_value hm).mpr he,ha⟩

abbrev OrbitKey (p : Parameters) := ↥(representatives p) ⊕ ↥(axisLabels p)

def basePoint (p : Parameters) : OrbitKey p → Config
  | .inl y => y.val
  | .inr j => axisBase p j.val

theorem base_winner (hp : Admissible p) (k : OrbitKey p) : Winner p (basePoint p k) := by
  cases k with
  | inl y => exact y.property.1
  | inr j => exact ((axis_covered hp).mpr ⟨j.val,j.property,.inl rfl⟩).1

theorem axisBase_axis (p : Parameters) (j : Bool) : Axis (axisBase p j) := by
  cases j <;> simp [axisBase,Axis]

theorem axisBase_injective (p : Parameters) : Function.Injective (axisBase p) := by
  rintro (_ | _) (_ | _) h <;> simp [axisBase] at h ⊢

theorem base_injective (p : Parameters) : Function.Injective (basePoint p) := by
  rintro (x | i) (y | j) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact False.elim (x.property.2.1 (h.symm ▸ axisBase_axis p j.val : Axis (basePoint p (.inl x))))
  · exact False.elim (y.property.2.1 (h ▸ axisBase_axis p i.val : Axis (basePoint p (.inl y))))
  · exact congrArg Sum.inr (Subtype.ext (axisBase_injective p h))

theorem base_positive (p : Parameters) (k : OrbitKey p) :
    0 < (basePoint p k).w₁ ∨ ((basePoint p k).w₁ = 0 ∧ 0 < (basePoint p k).w₂) := by
  cases k with
  | inl y => exact .inl y.property.2.2
  | inr j => cases e : j.val <;> simp [basePoint,axisBase,e]

theorem base_ne_flip (p : Parameters) (i j : OrbitKey p) :
    basePoint p i ≠ flipWeights (basePoint p j) := by
  intro h
  have h₁ : (basePoint p i).w₁ = -(basePoint p j).w₁ := congrArg Config.w₁ h
  have h₂ : (basePoint p i).w₂ = -(basePoint p j).w₂ := congrArg Config.w₂ h
  rcases base_positive p i with hi | ⟨hi,hi'⟩ <;>
    rcases base_positive p j with hj | ⟨hj,hj'⟩ <;> linarith

def signedLift (p : Parameters) (q : Bool × OrbitKey p) : Config :=
  if q.1 then flipWeights (basePoint p q.2) else basePoint p q.2

theorem signed_injective (p : Parameters) : Function.Injective (signedLift p) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  cases s <;> cases t
  · exact congrArg (Prod.mk false) (base_injective p h)
  · exact False.elim (base_ne_flip p i j h)
  · exact False.elim (base_ne_flip p j i h.symm)
  · have hf : Function.LeftInverse flipWeights flipWeights := by
      intro z
      simp [flipWeights]
    exact congrArg (Prod.mk true) (base_injective p (hf.injective h))

def winnerLift (hp : Admissible p) (q : Bool × OrbitKey p) : ↥(winners p) :=
  ⟨signedLift p q,by
    have ho : SameOrbit (basePoint p q.2) (signedLift p q) := by
      unfold signedLift
      split
      · exact .inr rfl
      · exact .inl rfl
    exact fun y => (orbit_value p ho).trans_le (base_winner hp q.2 y)⟩

theorem winnerLift_bijective (hp : Admissible p) : Function.Bijective (winnerLift hp) := by
  refine ⟨fun _ _ h => signed_injective p (congrArg Subtype.val h),?_⟩
  rintro ⟨z,hw⟩
  have key : ∃ k : OrbitKey p, SameOrbit (basePoint p k) z := by
    by_cases ha : Axis z
    · obtain ⟨j,hj,ho⟩ := (axis_covered hp).mp ⟨hw,ha⟩
      exact ⟨.inr ⟨j,hj⟩,ho⟩
    · obtain ⟨y,⟨hy,ho⟩,_⟩ := unique_representative hw ha
      exact ⟨.inl ⟨y,hy⟩,ho⟩
  obtain ⟨k,h | h⟩ := key
  · exact ⟨(false,k),Subtype.ext h.symm⟩
  · exact ⟨(true,k),Subtype.ext h.symm⟩

def winnerEquiv (hp : Admissible p) : Bool × OrbitKey p ≃ ↥(winners p) :=
  Equiv.ofBijective _ (winnerLift_bijective hp)

def systemWinnerEquiv (hp : Admissible p) (hu : SystemSelected p u) :
    Bool × (↥(rootSet p u) ⊕ ↥(axisLabels p)) ≃ ↥(winners p) :=
  (Equiv.prodCongr (Equiv.refl Bool)
    (Equiv.sumCongr (rootRepEquiv hp ((system_selected_iff hp).mp hu)) (Equiv.refl _))).trans
      (winnerEquiv hp)

theorem selected_axis_label (hp : Admissible p) (hu : Selected p u) (j : Bool) :
    j ∈ axisLabels p ↔ u = axisValue p.S p.I ∧ (if j then 1 ≤ p.I else p.I ≤ 1) := by
  refine and_congr_left fun _ => ?_
  constructor
  · exact fun h => (minimum_value_unique hp).unique ((selected_minimum hp).mp hu) h
  · exact fun e => e ▸ (selected_minimum hp).mp hu

theorem signed_same_iff (p : Parameters) (x y : Bool × OrbitKey p) :
    SameOrbit (signedLift p x) (signedLift p y) ↔ x.2 = y.2 := by
  have flip : flipWeights (signedLift p x) = signedLift p (!x.1,x.2) := by
    rcases x with ⟨s,i⟩
    cases s <;> simp [signedLift,flipWeights]
  constructor
  · rw [SameOrbit,flip]
    rintro (h | h) <;> have e := congrArg Prod.snd (signed_injective p h).symm <;> exact e
  · rcases x with ⟨s,i⟩
    rcases y with ⟨t,j⟩
    change i = j → _
    rintro rfl
    rw [SameOrbit,flip]
    cases s <;> cases t <;> simp

theorem orbit_tie_iff (hp : Admissible p) :
    OrbitTie p ↔ ∃ i j : OrbitKey p, i ≠ j := by
  constructor
  · rintro ⟨x,y,hx,hy,hn⟩
    obtain ⟨a,ha⟩ := (winnerLift_bijective hp).2 ⟨x,hx⟩
    obtain ⟨b,hb⟩ := (winnerLift_bijective hp).2 ⟨y,hy⟩
    have ex : signedLift p a = x := congrArg Subtype.val ha
    have ey : signedLift p b = y := congrArg Subtype.val hb
    rw [← ex,← ey,signed_same_iff] at hn
    exact ⟨_,_,hn⟩
  · rintro ⟨i,j,h⟩
    exact ⟨_,_,(winnerLift hp (false,i)).property,(winnerLift hp (false,j)).property,
      fun ho => h ((signed_same_iff p (false,i) (false,j)).mp ho)⟩

theorem system_lift_root (hp : Admissible p) (hu : SystemSelected p u)
    (s : Bool) (x : ↥(rootSet p u)) :
    (systemWinnerEquiv hp hu (s,.inl x)).val =
      if s then flipWeights (chartMap x.val) else chartMap x.val := rfl

theorem system_lift_axis (hp : Admissible p) (hu : SystemSelected p u)
    (s : Bool) (j : ↥(axisLabels p)) :
    (systemWinnerEquiv hp hu (s,.inr j)).val =
      if s then flipWeights (axisBase p j.val) else axisBase p j.val := rfl

#print axioms orbit_value
#print axioms unique_representative
#print axioms winner_structure
#print axioms rootRepEquiv
#print axioms unique_lift
#print axioms nonaxis_tie_iff
#print axioms swap_winner_distinct
#print axioms axisLabels
#print axioms axisBase
#print axioms axis_covered
#print axioms OrbitKey
#print axioms basePoint
#print axioms base_winner
#print axioms axisBase_axis
#print axioms axisBase_injective
#print axioms base_injective
#print axioms base_positive
#print axioms base_ne_flip
#print axioms signedLift
#print axioms signed_injective
#print axioms winnerLift
#print axioms winnerLift_bijective
#print axioms winnerEquiv
#print axioms systemWinnerEquiv
#print axioms selected_axis_label
#print axioms signed_same_iff
#print axioms orbit_tie_iff
#print axioms system_lift_root
#print axioms system_lift_axis

end
end MaisO51
