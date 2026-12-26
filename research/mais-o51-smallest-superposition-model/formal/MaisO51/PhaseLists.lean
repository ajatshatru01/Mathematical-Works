import MaisO51.WinnerBound
import MaisO51.Disappearance

namespace MaisO51
noncomputable section
open Set Filter Topology
variable {p : Parameters} {f : Phase}

theorem phase_exists (hp : Admissible p) : ∃ f, HasPhase p f := by
  classical
  let s := (winning_finiteness hp).1.toFinset
  refine ⟨⟨decide (∃ z, Winner p z ∧ z.w₂ = 0 ∧ z.w₁ ≠ 0),
    decide (∃ z, Winner p z ∧ z.w₁ = 0 ∧ z.w₂ ≠ 0),s.toList.map label⟩,
    hp,decide_eq_true_iff,decide_eq_true_iff,s.toList,s.nodup_toList,?_,rfl⟩
  intro z
  simp [s,representatives]

theorem phase_length (hf : HasPhase p f) :
    f.labels.length = (representatives p).ncard := by
  classical
  obtain ⟨xs,hx,he,hl⟩ := hf.2.2.2
  have e : representatives p = (xs.toFinset : Set Config) := by
    ext z
    simp [representatives,he]
  rw [← hl,List.length_map,e,Set.ncard_coe_Finset,List.toFinset_card_of_nodup hx]

theorem phase_bound (hf : HasPhase p f) : f.labels.length ≤ 640 :=
  (phase_length hf).trans_le (representatives_bound hf.1)

theorem phase_complete (hf : HasPhase p f) (xs : List Config)
    (hx : xs.Nodup) (he : ∀ z, z ∈ xs ↔ Representative p z) :
    f.labels.Perm (xs.map label) := by
  obtain ⟨ys,hy,hu,hl⟩ := hf.2.2.2
  rw [← hl]
  exact ((List.perm_ext_iff_of_nodup hy hx).mpr (fun z => (hu z).trans (he z).symm)).map label

theorem axis_flags (hf : HasPhase p f) {m : ℝ} (hm : MinimumAt p m) :
    (f.firstAxis = true ↔ m = axisValue p.S p.I ∧ p.I ≤ 1) ∧
    (f.secondAxis = true ↔ m = axisValue p.S p.I ∧ 1 ≤ p.I) := by
  have h := selected_axis_label hf.1 ((selected_minimum hf.1).mpr hm)
  have a := h false
  have b := h true
  simp only [Bool.false_eq_true,if_false,if_true] at a b
  rw [hf.2.1,hf.2.2.1,← a,← b]
  constructor
  · constructor
    · rintro ⟨z,hw,hz,hne⟩
      obtain ⟨j,hj,hu⟩ := (axis_covered hf.1).mp ⟨hw,by simp [Axis,hz]⟩
      cases j
      · exact hj
      · rcases hu with rfl|rfl <;> simp [axisBase,flipWeights] at hne
    · intro hj
      exact ⟨axisBase p false,((axis_covered hf.1).mpr ⟨false,hj,Or.inl rfl⟩).1,rfl,one_ne_zero⟩
  · constructor
    · rintro ⟨z,hw,hz,hne⟩
      obtain ⟨j,hj,hu⟩ := (axis_covered hf.1).mp ⟨hw,by simp [Axis,hz]⟩
      cases j
      · rcases hu with rfl|rfl <;> simp [axisBase,flipWeights] at hne
      · exact hj
    · intro hj
      exact ⟨axisBase p true,((axis_covered hf.1).mpr ⟨true,hj,Or.inl rfl⟩).1,rfl,one_ne_zero⟩

theorem coexistence_count (hf : HasPhase p f) {m : ℝ} (hm : MinimumAt p m) :
    Coexistence p ↔ m = axisValue p.S p.I ∧ 1 ≤ f.labels.length := by
  rw [Coexistence,axis_occurs hf.1 ((selected_minimum hf.1).mpr hm),phase_length hf]
  apply and_congr_right
  intro _
  rw [Nat.one_le_iff_ne_zero,← Nat.pos_iff_ne_zero,Set.ncard_pos (winning_finiteness hf.1).1]
  constructor
  · rintro ⟨z,hw,hz⟩
    obtain ⟨y,⟨hy,_⟩,_⟩ := unique_representative hw hz
    exact ⟨y,hy⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,hz.1,hz.2.1⟩

theorem many_iff {α : Type} [Fintype α] :
    (∃ x y : α, x ≠ y) ↔ 2 ≤ Fintype.card α := by
  rw [show (2 ≤ Fintype.card α) = (1 < Fintype.card α) from rfl,
    Fintype.one_lt_card_iff]

theorem orbit_count (hf : HasPhase p f) {m : ℝ} (hm : MinimumAt p m) :
    OrbitTie p ↔ 2 ≤ f.labels.length ∨
      (1 ≤ f.labels.length ∧ m = axisValue p.S p.I) ∨
      (m = axisValue p.S p.I ∧ p.I = 1) := by
  classical
  letI := (winning_finiteness hf.1).1.fintype
  letI := (axisLabels p).toFinite.fintype
  have he : MinimumAt p (axisValue p.S p.I) ↔ m = axisValue p.S p.I :=
    ⟨fun h => (minimum_value_unique hf.1).unique hm h,fun h => h ▸ hm⟩
  rw [orbit_tie_iff hf.1,many_iff,phase_length hf]
  unfold OrbitKey
  rw [Fintype.card_sum,← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Set.Nat.card_coe_set_eq,Set.Nat.card_coe_set_eq,axis_label_count]
  unfold AxisCount
  simp only [he]
  by_cases h : m = axisValue p.S p.I
  · rw [if_pos h]
    by_cases hi : p.I = 1
    · rw [if_pos hi]
      exact iff_of_true (by omega) (Or.inr (Or.inr ⟨h,hi⟩))
    · rw [if_neg hi]
      constructor
      · intro u
        exact Or.inr (Or.inl ⟨by omega,h⟩)
      · rintro (u|⟨u,_⟩|⟨_,u⟩)
        · omega
        · omega
        · contradiction
  · rw [if_neg h,Nat.add_zero]
    exact ⟨Or.inl,fun u => u.elim id (fun v => v.elim (fun w => (h w.2).elim)
      (fun w => (h w.1).elim))⟩

theorem nonaxis_count (hf : HasPhase p f) :
    NonaxisTie p ↔ 2 ≤ f.labels.length := by
  letI := (winning_finiteness hf.1).1.fintype
  rw [phase_length hf,← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← many_iff]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun e => h (congrArg Subtype.val e)⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,x.property,y.property,fun e => h (Subtype.ext e)⟩

theorem phase_multiplicity (hf : HasPhase p f) (q : Label → Bool) :
    (f.labels.filter q).length = {z | Representative p z ∧ q (label z) = true}.ncard := by
  classical
  obtain ⟨xs,hx,he,hl⟩ := hf.2.2.2
  have e : {z | Representative p z ∧ q (label z) = true} =
      ((xs.filter (q ∘ label)).toFinset : Set Config) := by
    ext z
    simp [he]
  rw [e,Set.ncard_coe_Finset,List.toFinset_card_of_nodup (hx.filter _),← hl,
    List.filter_map,List.length_map]

theorem phase_empty (hf : HasPhase p f) :
    f.labels = [] ↔ ∀ z, ¬ Representative p z := by
  obtain ⟨xs,_,he,hl⟩ := hf.2.2.2
  rw [← hl,List.map_eq_nil_iff]
  simp_rw [← he]
  cases xs with
  | nil => simp
  | cons x xs => exact iff_of_false (by simp) (fun h => h x (List.mem_cons_self ..))

theorem label_zero (x : Config) (j : Bool) (i : Fin 4) :
    ((label x).signs j i = 1 ↔ corner x j i = 0) ∧
    (activeCorner x j i = true ↔ (label x).signs j i ≠ 0) := by
  rcases lt_trichotomy (corner x j i) 0 with h|h|h
  · simp [label,signCode,activeCorner,h,h.ne,not_le.mpr h]
  · simp [label,signCode,activeCorner,h]
  · simp [label,signCode,activeCorner,h.ne',h.le,not_lt.mpr h.le]

theorem sign_scale {a : ℝ} (ha : 0 < a) (b : ℝ) : signCode (a*b) = signCode b := by
  have h : a*b < 0 ↔ b < 0 := by
    rw [← mul_zero a, mul_lt_mul_iff_of_pos_left ha,mul_zero]
  simp [signCode,h,ha.ne']

theorem order_label {z : Config} (hz : ¬ Axis z) :
    (label z).order = signCode ((z.w₁^2)^2-(z.w₁*z.w₂)^2) := by
  have h : z.w₁ ≠ 0 := left_ne_zero_of_mul (show z.w₁*z.w₂ ≠ 0 from hz)
  rw [show (z.w₁^2)^2-(z.w₁*z.w₂)^2 = z.w₁^2*(z.w₁^2-z.w₂^2) by ring,
    sign_scale (sq_pos_of_ne_zero h)]
  rfl

theorem phase_indexed (p : Parameters) (f : Phase) :
    HasPhase p f ↔ Admissible p ∧
      (f.firstAxis = true ↔ ∃ z, Winner p z ∧ z.w₂ = 0 ∧ z.w₁ ≠ 0) ∧
      (f.secondAxis = true ↔ ∃ z, Winner p z ∧ z.w₁ = 0 ∧ z.w₂ ≠ 0) ∧
      ∃ g : Fin f.labels.length → Config, Function.Injective g ∧
        (∀ z, Representative p z ↔ ∃ i, g i = z) ∧
        ∀ i, label (g i) = f.labels.get i := by
  rcases f with ⟨a,b,ls⟩
  simp only [HasPhase]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨xs,hx,he,rfl⟩
    let h : (xs.map label).length = xs.length := List.length_map label
    refine ⟨fun i => xs.get (Fin.cast h i),?_,?_,?_⟩
    · intro i j e
      have hh := congrArg Fin.val (List.nodup_iff_injective_get.mp hx e)
      exact Fin.ext hh
    · intro z
      rw [← he,List.mem_iff_get]
      exact ⟨fun ⟨i,hi⟩ => ⟨Fin.cast h.symm i,hi⟩,fun ⟨i,hi⟩ => ⟨Fin.cast h i,hi⟩⟩
    · intro i
      simp [List.get_eq_getElem]
  · rintro ⟨g,hg,he,hl⟩
    refine ⟨List.ofFn g,List.nodup_iff_injective_get.mpr ?_,?_,?_⟩
    · intro i j hij
      rw [List.get_ofFn,List.get_ofFn] at hij
      have hh := congrArg Fin.val (hg hij)
      exact Fin.ext hh
    · intro z
      simp [he,List.mem_ofFn,Set.mem_range]
    · rw [List.map_ofFn,show label ∘ g = ls.get from funext hl,List.ofFn_get]

#print axioms phase_exists
#print axioms phase_length
#print axioms phase_bound
#print axioms phase_complete
#print axioms axis_flags
#print axioms coexistence_count
#print axioms many_iff
#print axioms orbit_count
#print axioms nonaxis_count
#print axioms phase_multiplicity
#print axioms phase_empty
#print axioms label_zero
#print axioms sign_scale
#print axioms order_label
#print axioms phase_indexed

end
end MaisO51
