import MaisO51.PhaseLists
import MaisO51.PhysicalLimits

namespace MaisO51
noncomputable section
open Set Filter Topology
variable {p : Parameters} {f : Phase}


theorem activation_interface (h : ActivationChange p) : Interface p := by
  obtain ⟨x,j,i,b,hx,hl,hr⟩ := h
  have l := side_sign hl
  have r := side_sign hr
  refine ⟨x,j,i,hx,?_⟩
  cases b <;> simp at l r
  · exact le_antisymm l r
  · exact le_antisymm r l

theorem exchange_tie (h : Exchange p) : NonaxisTie p := by
  obtain ⟨x,y,hx,hy,hn,_⟩ := h
  exact ⟨x,y,hx,hy,hn⟩

theorem phase_interface (hf : HasPhase p f) :
    Interface p ↔ ∃ a ∈ f.labels, ∃ j i, a.signs j i = 1 := by
  obtain ⟨xs,_,he,hl⟩ := hf.2.2.2
  rw [← hl]
  constructor
  · rintro ⟨x,j,i,hx,hu⟩
    exact ⟨label x,List.mem_map.mpr ⟨x,(he x).mpr hx,rfl⟩,j,i,(label_zero x j i).1.mpr hu⟩
  · rintro ⟨a,ha,j,i,hu⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,j,i,(he x).mp hx,(label_zero x j i).1.mp hu⟩

def phaseTest (p : Parameters) (f : Phase) (m c : ℝ) : Event → Prop
  | .tie => 2 ≤ f.labels.length ∨ (1 ≤ f.labels.length ∧ m = axisValue p.S p.I) ∨
      (m = axisValue p.S p.I ∧ p.I = 1)
  | .nonaxisTie => 2 ≤ f.labels.length
  | .coexistence => m = axisValue p.S p.I ∧ 1 ≤ f.labels.length
  | .interfaceHit => ∃ a ∈ f.labels, ∃ j i, a.signs j i = 1
  | .activation => ∃ x j i side, Representative p x ∧
      SideSequence p false x (fun y => activeCorner y j i = side) ∧
      SideSequence p true x (fun y => activeCorner y j i = !side)
  | .exchange => ∃ x y, Representative p x ∧ Representative p y ∧ x ≠ y ∧
      SideSequence p false x (fun _ => True) ∧ ¬ SideSequence p true x (fun _ => True) ∧
      SideSequence p true y (fun _ => True) ∧ ¬ SideSequence p false y (fun _ => True)
  | .disappearance => p.lam = c

theorem event_test (hf : HasPhase p f) {m c : ℝ} (hm : MinimumAt p m) (hc : Cut p.S p.I c)
    (e : Event) : Occurs e p ↔ phaseTest p f m c e := by
  rw [Occurs.eq_def,and_iff_right hf.1]
  cases e with
  | tie => exact orbit_count hf hm
  | nonaxisTie => exact nonaxis_count hf
  | coexistence => exact coexistence_count hf hm
  | interfaceHit => exact phase_interface hf
  | activation => simp only [phaseTest,ActivationChange,side_sequence]
  | exchange => simp only [phaseTest,Exchange,side_sequence]
  | disappearance =>
    exact ⟨fun h => cut_eq_of_spec h hc,fun h => by change p.lam = c at h; subst c; exact hc⟩

theorem uniform_flag {α β : Type} {l : List α} {r : List β} {U : Set ℝ}
    (R : ℝ → α → β → Prop) (h : ∀ x ∈ U, List.Forall₂ (R x) l r)
    (hu : U.Nonempty) (b : β) (hb : b ∈ r) : ∃ a ∈ l, ∀ x ∈ U, R x a b := by
  obtain ⟨y,hy⟩ := hu
  obtain ⟨⟨i,hi⟩,rfl⟩ := List.mem_iff_get.mp hb
  have he : i < l.length := by rw [(h y hy).length_eq]; exact hi
  exact ⟨l.get ⟨i,he⟩,List.get_mem _ _,fun x hx => (List.forall₂_iff_get.mp (h x hx)).2 i he hi⟩

theorem sector_persistence {S I l : ℝ} {cuts : List ℝ} {row : SectorCode}
    (h : SectorCorrect S I cuts row l) (e : Event) :
    ∃ b ∈ row.2.1, ∀ r ∈ sector cuts l, b = true ↔ Occurs e ⟨S,I,r⟩ := by
  have he : e ∈ events := by cases e <;> simp [events]
  exact uniform_flag (fun r b a => b = true ↔ Occurs a ⟨S,I,r⟩) h.2.2.2.1
    ⟨l,h.2.1,h.2.2.1,fun _ _ => Iff.rfl⟩ e he

theorem branch_labels {S I r : ℝ} {U : Set ℝ} {gs : List (ℝ → Config)}
    {rows : List (List ℕ × List ℕ)} (hr : r ∈ U)
    (hg : List.Forall₂ (BranchCorrect S I U) rows gs) :
    gs.map (fun g => encodeLabel (g r)) = rows.map Prod.fst := by
  induction hg with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons (a.2.1 r hr).symm ih

theorem sector_fibres {S I l : ℝ} {cuts : List ℝ} {row : SectorCode}
    (h : SectorCorrect S I cuts row l) {r : ℝ} (hr : r ∈ sector cuts l)
    (hf : HasPhase ⟨S,I,r⟩ f) :
    ∃ zs : List Config, zs.Nodup ∧ (∀ z, z ∈ zs ↔ Winner ⟨S,I,r⟩ z) ∧
      zs.map encodeLabel = row.2.2.map Prod.fst ∧
      zs.length = 2*(f.labels.length + AxisCount ⟨S,I,r⟩) := by
  classical
  obtain ⟨gs,hg,hw⟩ := h.2.2.2.2
  let zs := gs.map (fun g => g r)
  obtain ⟨hn,he⟩ := hw r hr
  refine ⟨zs,hn,he,?_,?_⟩
  · unfold zs
    rw [List.map_map]
    exact branch_labels hr hg
  · have e : winners ⟨S,I,r⟩ = (zs.toFinset : Set Config) := by
      ext z
      simp only [winners,Set.mem_setOf_eq,Finset.mem_coe,List.mem_toFinset]
      exact (he z).symm
    rw [phase_length hf,← physical_count hf.1,e,Set.ncard_coe_Finset,
      List.toFinset_card_of_nodup hn]

theorem persistent_axes {S c l : ℝ} (hs : 0 < S) (hu : S < 1)
    (hc : Cut S 1 c) (hl : c < l) :
    Occurs .tie ⟨S,1,l⟩ ∧ ¬ Occurs .nonaxisTie ⟨S,1,l⟩ ∧
      ¬ Occurs .exchange ⟨S,1,l⟩ ∧ ¬ Occurs .activation ⟨S,1,l⟩ := by
  have h : RayDomain S 1 := ⟨hs,hu,one_pos⟩
  have hp := hc.1.trans_lt hl
  have ha : Admissible ⟨S,1,l⟩ := ⟨h,hp⟩
  have no (x : Config) (hx : Representative ⟨S,1,l⟩ x) : False :=
    hx.2.1 (axis_family_value ha x ((cut_above h hc hp hl x).mp hx.1)).1
  obtain ⟨f,hf⟩ := phase_exists ha
  refine ⟨⟨ha,(orbit_count hf (cut_minimum h hc hp hl.le)).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩,
    ?_,?_,?_⟩
  · intro h'
    obtain ⟨x,_,hx,_⟩ := (show NonaxisTie ⟨S,1,l⟩ from h'.2)
    exact no x hx
  · intro h'
    obtain ⟨x,_,hx,_⟩ := exchange_tie h'.2
    exact no x hx
  · intro h'
    obtain ⟨x,_,_,hx,_⟩ := activation_interface h'.2
    exact no x hx

theorem phase_target : ∀ p, Admissible p → (∃ f, HasPhase p f) ∧
    ∀ f, HasPhase p f → f.labels.length = (representatives p).ncard :=
  fun _ hp => ⟨phase_exists hp,fun _ hf => phase_length hf⟩

theorem diagram_remaining : DiagramTarget ↔
    GraphDescription ∧ CodeAdequacy ∧ PointProcedure ∧ RayProcedure :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,
   fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,phase_target⟩⟩

#print axioms activation_interface
#print axioms exchange_tie
#print axioms phase_interface
#print axioms phaseTest
#print axioms event_test
#print axioms uniform_flag
#print axioms sector_persistence
#print axioms branch_labels
#print axioms sector_fibres
#print axioms persistent_axes
#print axioms phase_target
#print axioms diagram_remaining

end
end MaisO51
