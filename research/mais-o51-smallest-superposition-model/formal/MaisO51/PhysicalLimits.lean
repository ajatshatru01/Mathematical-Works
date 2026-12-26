import MaisO51.Attainment

namespace MaisO51
noncomputable section
open Set Filter Topology
variable {p : Parameters} {f : Phase}

def paramVec (p : Parameters) := (p.S,p.I,p.lam)

theorem sq_ball {a b c d ε : ℝ} (he : 0 < ε) :
    (a^2+b^2+c^2+d^2 < ε^2 → max |a| (max |b| (max |c| |d|)) < ε) ∧
    (max |a| (max |b| (max |c| |d|)) < ε/2 → a^2+b^2+c^2+d^2 < ε^2) := by
  have aux (x t : ℝ) (ht : 0 < t) : |x| < t ↔ x^2 < t^2 := by
    simpa [abs_of_pos ht] using (sq_lt_sq (a := x) (b := t)).symm
  simp only [max_lt_iff,aux _ ε he,aux _ (ε/2) (half_pos he)]
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  · rintro ⟨ha,hb,hc,hd⟩
    linarith

theorem physical_ball (x y : Config) {ε : ℝ} (he : 0 < ε) :
    (configDistSq x y < ε^2 → dist (coords x) (coords y) < ε) ∧
    (dist (coords x) (coords y) < ε/2 → configDistSq x y < ε^2) := by
  simp only [configDistSq,coords,Prod.dist_eq,Real.dist_eq]
  exact sq_ball he

theorem parameter_ball (p r : Parameters) {ε : ℝ} (he : 0 < ε) :
    (paramDistSq p r < ε^2 → dist (paramVec p) (paramVec r) < ε) ∧
    (dist (paramVec p) (paramVec r) < ε/2 → paramDistSq p r < ε^2) := by
  simp only [paramDistSq,paramVec,Prod.dist_eq,Real.dist_eq]
  simpa [max_eq_left (abs_nonneg (p.lam-r.lam))] using
    (sq_ball (a := p.S-r.S) (b := p.I-r.I) (c := p.lam-r.lam) (d := 0) he)

def paramRegion (P : Parameters → Prop) :=
  paramVec '' {r | Admissible r ∧ P r}

theorem approaches_closure (P : Parameters → Prop) (p : Parameters) :
    Approaches P p ↔ paramVec p ∈ closure (paramRegion P) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨r,hr,hu,hd⟩ := h ε he
    exact ⟨_,⟨r,⟨hr,hu⟩,rfl⟩,(parameter_ball p r he).1 hd⟩
  · intro h ε he
    obtain ⟨_,⟨r,⟨hr,hu⟩,rfl⟩,hd⟩ := h _ (half_pos he)
    exact ⟨r,hr,hu,(parameter_ball p r he).2 hd⟩

theorem relative_boundary (P : Parameters → Prop) (p : Parameters) :
    RelativeBoundary P p ↔ Admissible p ∧ paramVec p ∈
      closure (paramRegion P) ∩ closure (paramRegion (fun r => ¬ P r)) := by
  rw [RelativeBoundary,approaches_closure,approaches_closure,mem_inter_iff]

def physicalGraph (P : Parameters → Prop) :=
  {z | ∃ r y, Admissible r ∧ P r ∧ Winner r y ∧ (paramVec r,coords y) = z}

theorem incidence_closure (P : Parameters → Prop) (p : Parameters) (x : Config) :
    Incident P p x ↔ (paramVec p,coords x) ∈ closure (physicalGraph P) := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨r,y,hr,hu,hw,hd,hx⟩ := h ε he
    refine ⟨_,⟨r,y,hr,hu,hw,rfl⟩,?_⟩
    rw [Prod.dist_eq]
    exact max_lt ((parameter_ball p r he).1 hd) ((physical_ball x y he).1 hx)
  · intro h ε he
    obtain ⟨_,⟨r,y,hr,hu,hw,rfl⟩,hd⟩ := h _ (half_pos he)
    rw [Prod.dist_eq,max_lt_iff] at hd
    exact ⟨r,y,hr,hu,hw,(parameter_ball p r he).2 hd.1,(physical_ball x y he).2 hd.2⟩

def SideSequence (p : Parameters) (right : Bool) (x : Config) (test : Config → Prop) :=
  ∃ (l : ℕ → ℝ) (y : ℕ → Config), Tendsto l atTop (𝓝 p.lam) ∧
    Tendsto (coords ∘ y) atTop (𝓝 (coords x)) ∧
    ∀ n, 0 < l n ∧ (if right then p.lam < l n else l n < p.lam) ∧
      Representative ⟨p.S,p.I,l n⟩ (y n) ∧ test (y n)

theorem side_sequence (p : Parameters) (right : Bool) (x : Config) (test : Config → Prop) :
    SideLimit p right x test ↔ SideSequence p right x test := by
  constructor
  · intro h
    let u (n : ℕ) : ℝ := 1/(n+1 : ℝ)
    have hu (n) : 0 < u n := by unfold u; positivity
    have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose l y hl hs hd hw hb hx using fun n => h _ (hu n)
    refine ⟨l,y,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_,
      fun n => ⟨hl n,hs n,hw n,hb n⟩⟩
    · intro ε he
      filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
      rw [Real.dist_eq]
      exact (hd n).trans hn
    · intro ε he
      filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
      rw [dist_comm]
      exact ((physical_ball x (y n) (hu n)).1 (hx n)).trans hn
  · rintro ⟨l,y,hl,hy,h⟩ ε he
    obtain ⟨n,hu,hv⟩ := ((Metric.tendsto_nhds.mp hl ε he).and
      (Metric.tendsto_nhds.mp hy _ (half_pos he))).exists
    rw [Real.dist_eq] at hu
    rw [dist_comm] at hv
    exact ⟨l n,y n,(h n).1,(h n).2.1,hu,(h n).2.2.1,(h n).2.2.2,
      (physical_ball x (y n) he).2 hv⟩

theorem corner_cont (j : Bool) (i : Fin 4) :
    Continuous (fun u : Physical => corner (unpack u) j i) := by
  cases j <;> fin_cases i <;> simp [corner,unpack] <;> fun_prop

theorem side_sign {right side : Bool} {x : Config} {j : Bool} {i : Fin 4}
    (h : SideLimit p right x (fun y => activeCorner y j i = side)) :
    if side then 0 ≤ corner x j i else corner x j i ≤ 0 := by
  obtain ⟨l,y,_,ht,hw⟩ := (side_sequence _ _ _ _).mp h
  have hu : Tendsto (fun n => corner (y n) j i) atTop (𝓝 (corner x j i)) :=
    ((corner_cont j i).tendsto (coords x)).comp ht
  have he (n) := (hw n).2.2.2
  cases side
  · apply le_of_tendsto hu
    exact Eventually.of_forall fun n => le_of_lt (by simpa [activeCorner] using he n)
  · apply ge_of_tendsto hu
    exact Eventually.of_forall fun n => by simpa [activeCorner] using he n

theorem incident_at_zero (P : Parameters → Prop) (S I : ℝ) (x : Config) :
    Incident P ⟨S,I,0⟩ x ↔ ((S,I,(0 : ℝ)),coords x) ∈ closure (physicalGraph P) :=
  incidence_closure _ _ _

theorem boundary_approach {P : Parameters → Prop} (h : RelativeBoundary P p) (ε : ℝ)
    (he : 0 < ε) : ∃ a b, Admissible a ∧ Admissible b ∧ P a ∧ ¬ P b ∧ a ≠ b ∧
      paramDistSq p a < ε^2 ∧ paramDistSq p b < ε^2 := by
  obtain ⟨a,ha,hu,hd⟩ := h.2.1 ε he
  obtain ⟨b,hb,hv,hk⟩ := h.2.2 ε he
  exact ⟨a,b,ha,hb,hu,hv,fun e => hv (e ▸ hu),hd,hk⟩

#print axioms paramVec
#print axioms sq_ball
#print axioms physical_ball
#print axioms parameter_ball
#print axioms paramRegion
#print axioms approaches_closure
#print axioms relative_boundary
#print axioms physicalGraph
#print axioms incidence_closure
#print axioms SideSequence
#print axioms side_sequence
#print axioms corner_cont
#print axioms side_sign
#print axioms incident_at_zero
#print axioms boundary_approach

end
end MaisO51
