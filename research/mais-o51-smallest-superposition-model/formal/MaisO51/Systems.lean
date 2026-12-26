import MaisO51.Stationarity

/-! Division-free numerators and the signed family of stationary equations. -/
namespace MaisO51
open Filter Topology
noncomputable section

variable {p : Parameters} {s u : ℝ} {x : Physical} {c d : CornerCode} {z : Config}

theorem branch_scale (c : CornerCode) (i : Fin 4) (n : ℕ) (k y : ℝ) :
    branchTable c i n (k*y) = k^n * branchTable c i n y := by
  simp only [branchTable,branchPower]
  split <;> simp [mul_pow]

/-- Signal A/k. The four corner arguments have been multiplied by k. -/
def clearedPiece (S : ℝ) (c : CornerCode) (k A z b : ℝ) : ℝ :=
  let T := branchTable c
  let q := qVal S
  let r := T 1 3 (k*b+A) - T 0 3 (k*b)
  let v := T 2 3 (k*b+k*z) - T 0 3 (k*b)
  let w := T 3 4 (k*b+A+k*z) - T 1 4 (k*b+A) - T 2 4 (k*b+k*z) + T 0 4 (k*b)
  4*q*k^3*A^2*z + 12*S^2*k*A^2*z*T 0 2 (k*b) + 4*S*q*k*A*z*r +
    4*S*q*A^2*v + q^2*A*w - 4*S*q*k^2*z*(3*T 1 2 (k*b+A)*A-r) -
    q^2*k*((4*T 3 3 (k*b+A+k*z) - 4*T 1 3 (k*b+A))*A-w)

set_option maxHeartbeats 1500000 in
theorem cleared_piece_eq (S : ℝ) (c : CornerCode) {k A z : ℝ} (b : ℝ)
    (hk : k ≠ 0) (ha : A ≠ 0) (hz : z ≠ 0) :
    clearedPiece S c k A z b = 12*k^3*A^2*z * chamberLoss S c (A/k,z,b) := by
  have e : k*b+A = k*(b+A/k) := by field_simp; ring
  have h : k*b+A+k*z = k*(b+A/k+z) := by rw [e, mul_add k (b+A/k)]
  simp only [clearedPiece,h]
  simp only [e,← mul_add k b z,branch_scale,chamberLoss,lossFormula,
    momentFormula,momentSlope]
  field_simp
  ring

def clearing (x : Physical) : ℝ := 12*x.1^3*x.2.1^5

def numerator (p : Parameters) (s : ℝ) (c d : CornerCode) (x : Physical) : ℝ :=
  s*x.1*x.2.1^4 * clearedPiece p.S c 1 x.1 (s*x.2.1) x.2.2.1 +
  p.I*s * clearedPiece p.S d x.1 (x.2.1^2) (s*x.2.1) x.2.2.2 +
  clearing x * (2*p.lam*x.2.1^2)

theorem numerator_eq (p : Parameters) (c d : CornerCode) (hx : JointDomain s x) :
    numerator p s c d x = clearing x * jointExtension p s c d x := by
  rw [numerator,cleared_piece_eq _ _ _ one_ne_zero hx.2.1.ne' (joint_cross_ne hx),
    cleared_piece_eq _ _ _ hx.2.1.ne' (pow_ne_zero 2 hx.2.2.ne') (joint_cross_ne hx),div_one]
  unfold clearing jointExtension firstInput secondInput
  rcases hx.1 with rfl | rfl <;> ring

def part₁ (f : Physical → ℝ) (x : Physical) : ℝ :=
  deriv (fun r => f (r, x.2.1, x.2.2.1, x.2.2.2)) x.1

def part₂ (f : Physical → ℝ) (x : Physical) : ℝ :=
  deriv (fun r => f (x.1, r, x.2.2.1, x.2.2.2)) x.2.1

def part₃ (f : Physical → ℝ) (x : Physical) : ℝ :=
  deriv (fun r => f (x.1, x.2.1, r, x.2.2.2)) x.2.2.1

def part₄ (f : Physical → ℝ) (x : Physical) : ℝ :=
  deriv (fun r => f (x.1, x.2.1, x.2.2.1, r)) x.2.2.2

def Equations (N : Physical → ℝ) (x : Physical) (u : ℝ) : Prop :=
  x.1 * part₁ N x - 3*N x = 0 ∧ x.2.1 * part₂ N x - 5*N x = 0 ∧
  part₃ N x = 0 ∧ part₄ N x = 0 ∧ N x - u*clearing x = 0

theorem clearing_positive (hx : JointDomain s x) :
    0 < clearing x ∧ 0 < x.1 * clearing x ∧ 0 < x.2.1 * clearing x := by
  have h : 0 < clearing x := mul_pos (mul_pos (by norm_num) (pow_pos hx.2.1 3)) (pow_pos hx.2.2 5)
  exact ⟨h,mul_pos hx.2.1 h,mul_pos hx.2.2 h⟩

theorem part_values {f : Physical → ℝ} {L : Physical →L[ℝ] ℝ} (h : HasFDerivAt f L x) :
    part₁ f x = L (1, 0, 0, 0) ∧
    part₂ f x = L (0, 1, 0, 0) ∧
    part₃ f x = L (0, 0, 1, 0) ∧
    part₄ f x = L (0, 0, 0, 1) := by
  obtain ⟨a,b,c,d⟩ := row_derivatives h
  exact ⟨a.deriv,b.deriv,c.deriv,d.deriv⟩

theorem parts_zero {f : Physical → ℝ} (h : DifferentiableAt ℝ f x) :
    (part₁ f x = 0 ∧ part₂ f x = 0 ∧ part₃ f x = 0 ∧ part₄ f x = 0) ↔
      HasFDerivAt (𝕜 := ℝ) f 0 x := by
  obtain ⟨a,b,c,d⟩ := row_derivatives h.hasFDerivAt
  rw [← four_zero_iff h]
  constructor
  · rintro ⟨e,g,i,j⟩
    rw [a.deriv.symm.trans e] at a
    rw [b.deriv.symm.trans g] at b
    rw [c.deriv.symm.trans i] at c
    rw [d.deriv.symm.trans j] at d
    exact ⟨a,b,c,d⟩
  · rintro ⟨e,g,i,j⟩
    exact ⟨e.deriv,g.deriv,i.deriv,j.deriv⟩

theorem clearing_derivatives (x : Physical) :
    DifferentiableAt ℝ clearing x ∧ part₁ clearing x = 12*(3*x.1^2)*x.2.1^5 ∧
    part₂ clearing x = 12*x.1^3*(5*x.2.1^4) ∧ part₃ clearing x = 0 ∧ part₄ clearing x = 0 := by
  have h : DifferentiableAt ℝ id x := differentiableAt_id
  refine ⟨((differentiableAt_const (12:ℝ)).mul (h.fst.pow 3)).mul (h.snd.fst.pow 5),?_,?_,?_,?_⟩
  · simpa only [Nat.cast_ofNat,mul_one] using
      ((((hasDerivAt_id' x.1).pow 3).const_mul 12).mul_const (x.2.1^5)).deriv
  · simpa only [Nat.cast_ofNat,mul_one] using
      (((hasDerivAt_id' x.2.1).pow 5).const_mul (12*x.1^3)).deriv
  · exact (hasDerivAt_const x.2.2.1 (clearing x)).deriv
  · exact (hasDerivAt_const x.2.2.2 (clearing x)).deriv

theorem product_parts {N f : Physical → ℝ} (h : DifferentiableAt ℝ f x)
    (e : N =ᶠ[𝓝 x] (fun y => clearing y * f y)) :
    part₁ N x = clearing x * part₁ f x + f x * part₁ clearing x ∧
    part₂ N x = clearing x * part₂ f x + f x * part₂ clearing x ∧
    part₃ N x = clearing x * part₃ f x + f x * part₃ clearing x ∧
    part₄ N x = clearing x * part₄ f x + f x * part₄ clearing x := by
  have k := (clearing_derivatives x).1.hasFDerivAt
  obtain ⟨a,b,c,d⟩ := part_values ((k.mul h.hasFDerivAt).congr_of_eventuallyEq e)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := part_values h.hasFDerivAt
  obtain ⟨k₁,k₂,k₃,k₄⟩ := part_values k
  rw [e₁,e₂,e₃,e₄,k₁,k₂,k₃,k₄]
  exact ⟨a,b,c,d⟩

theorem equations_iff {N f : Physical → ℝ} (hx : JointDomain s x)
    (h : DifferentiableAt ℝ f x) (e : N =ᶠ[𝓝 x] (fun y => clearing y * f y)) :
    Equations N x u ↔ HasFDerivAt (𝕜 := ℝ) f 0 x ∧ f x = u := by
  obtain ⟨a,b,c,d⟩ := product_parts h e
  obtain ⟨_,r,t,v,w⟩ := clearing_derivatives x
  obtain ⟨hD,ha,ht⟩ := clearing_positive hx
  have ea : x.1 * part₁ N x - 3*N x = x.1 * clearing x * part₁ f x := by
    rw [a,r,e.eq_of_nhds]
    unfold clearing
    ring
  have et : x.2.1 * part₂ N x - 5*N x = x.2.1 * clearing x * part₂ f x := by
    rw [b,t,e.eq_of_nhds]
    unfold clearing
    ring
  have ev : N x - u*clearing x = clearing x * (f x - u) := by rw [e.eq_of_nhds]; ring
  rw [Equations,ea,et,c,d,v,w,ev,← parts_zero h]
  simp only [mul_zero,add_zero,mul_eq_zero,ha.ne',ht.ne',hD.ne',false_or,sub_eq_zero,and_assoc]

abbrev SystemIndex := Bool × CornerCode × CornerCode

def systemSign (i : SystemIndex) : ℝ := if i.1 then 1 else -1

def systems : List SystemIndex :=
  ([true] ×ˢ (positiveCodes ×ˢ positiveCodes)) ++ ([false] ×ˢ (negativeCodes ×ˢ negativeCodes))

theorem seventy_two : systems.length = 72 ∧ systems.Nodup := by
  obtain ⟨a,b,h,k⟩ := twelve_codes
  constructor
  · simp only [systems,List.length_append,List.length_product,h,k]
    decide
  · rw [systems,List.nodup_append]
    refine ⟨(List.nodup_singleton _).product (a.product a),
      (List.nodup_singleton _).product (b.product b),?_⟩
    rintro ⟨i,c,d⟩ hi hj
    simp only [List.mem_product,List.mem_singleton] at hi hj
    exact absurd (hi.1.symm.trans hj.1) (by decide)

theorem listed_system (hs : s = -1 ∨ s = 1)
    (hc : c ∈ signedCodes s) (hd : d ∈ signedCodes s) :
    ∃ i ∈ systems, systemSign i = s ∧ i.2.1 = c ∧ i.2.2 = d := by
  rcases hs with rfl | rfl
  · refine ⟨(false,c,d),?_,rfl,rfl,rfl⟩
    norm_num [signedCodes] at hc hd
    simp [systems,hc,hd]
  · refine ⟨(true,c,d),?_,rfl,rfl,rfl⟩
    norm_num [signedCodes] at hc hd
    simp [systems,hc,hd]

def SystemRoot (p : Parameters) (i : SystemIndex) (x : Physical) (u : ℝ) : Prop :=
  JointDomain (systemSign i) x ∧ Compatible (systemSign i) i.2.1 i.2.2 x ∧
  Equations (numerator p (systemSign i) i.2.1 i.2.2) x u

def Covered (p : Parameters) (z : Config) (u : ℝ) : Prop :=
  ∃ i ∈ systems, ∃ x, SystemRoot p i x u ∧ SameOrbit (chartMap (sheetPoint (systemSign i) x)) z

theorem stationary_iff (hp : Admissible p) (hx : JointDomain s x)
    (hc : Compatible s c d x) (hz : SameOrbit (chartMap (sheetPoint s x)) z) :
    Equations (numerator p s c d) x u ↔ Candidate p z ∧ loss p z = u := by
  obtain ⟨_,he,hz'⟩ := candidate_chart hp hx hc hz
  have hf := (joint_match hp hx hc).2.1.differentiableAt le_rfl
  have h : numerator p s c d =ᶠ[𝓝 x] (fun y => clearing y * jointExtension p s c d y) := by
    filter_upwards [joint_open hx] with y hy
    exact numerator_eq p c d hy
  rw [equations_iff hx hf h,hz',he]

theorem root_realized (hp : Admissible p) {i : SystemIndex} (hr : SystemRoot p i x u) :
    Candidate p (chartMap (sheetPoint (systemSign i) x)) ∧
    loss p (chartMap (sheetPoint (systemSign i) x)) = u :=
  (stationary_iff hp hr.1 hr.2.1 (Or.inl rfl)).mp hr.2.2

theorem covered_iff (hp : Admissible p) : Covered p z u ↔ Candidate p z ∧ loss p z = u := by
  constructor
  · rintro ⟨i,_,x,hr,hz⟩
    exact (stationary_iff hp hr.1 hr.2.1 hz).mp hr.2.2
  · rintro ⟨hz,hu⟩
    let y := chartCoords z
    let x : Physical := (y.a,y.t,y.b₁,y.b₂)
    have hx : JointDomain y.σ x := (chart_valid_iff z).mpr hz.1
    obtain ⟨c,hc,d,hd,h⟩ := joint_cover hx
    obtain ⟨i,hi,hs,ec,ed⟩ := listed_system hx.1 hc hd
    refine ⟨i,hi,x,?_⟩
    unfold SystemRoot
    rw [hs,ec,ed]
    have ho : SameOrbit (chartMap (sheetPoint y.σ x)) z := chart_orbit z hz.1
    exact ⟨⟨hx,h,(stationary_iff hp hx h ho).mpr ⟨hz,hu⟩⟩,ho⟩

theorem winner_covered (hp : Admissible p) (hz : ¬ Axis z) (hw : Winner p z) :
    Covered p z (loss p z) :=
  (covered_iff hp).mpr ⟨winner_candidate hp hz hw,rfl⟩

/-- Real polynomials in the four chart variables, with parameters held fixed. -/
inductive Poly4 : (Physical → ℝ) → Prop where
  | const (a : ℝ) : Poly4 (fun _ => a)
  | a : Poly4 (fun x => x.1)
  | t : Poly4 (fun x => x.2.1)
  | b : Poly4 (fun x => x.2.2.1)
  | r : Poly4 (fun x => x.2.2.2)
  | add {f g} : Poly4 f → Poly4 g → Poly4 (fun x => f x + g x)
  | sub {f g} : Poly4 f → Poly4 g → Poly4 (fun x => f x - g x)
  | mul {f g} : Poly4 f → Poly4 g → Poly4 (fun x => f x * g x)

theorem poly_power {f : Physical → ℝ} (n : ℕ) (hf : Poly4 f) :
    Poly4 (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem poly_branch (c : CornerCode) (i : Fin 4) (n : ℕ) {f : Physical → ℝ} (hf : Poly4 f) :
    Poly4 (fun x => branchTable c i n (f x)) := by
  unfold branchTable branchPower
  by_cases h : codeAt c i = true
  · simp only [h,if_true]
    exact poly_power n hf
  · simp only [h,if_false]
    exact .const 0

set_option maxHeartbeats 800000 in
theorem poly_piece (S : ℝ) (c : CornerCode) {k A z b : Physical → ℝ}
    (hk : Poly4 k) (ha : Poly4 A) (hz : Poly4 z) (hb : Poly4 b) :
    Poly4 (fun x => clearedPiece S c (k x) (A x) (z x) (b x)) := by
  simp only [clearedPiece]
  repeat' first
    | assumption
    | apply Poly4.const
    | apply Poly4.sub
    | apply Poly4.add
    | apply Poly4.mul
    | apply poly_power
    | apply poly_branch

theorem poly_clearing : Poly4 clearing := by
  exact ((Poly4.const 12).mul (poly_power 3 .a)).mul (poly_power 5 .t)

theorem poly_numerator (p : Parameters) (s : ℝ) (c d : CornerCode) :
    Poly4 (numerator p s c d) := by
  have cross := (Poly4.const s).mul .t
  have h₁ := poly_piece p.S c (.const 1) .a cross .b
  have h₂ := poly_piece p.S d .a (poly_power 2 .t) cross .r
  have factor := ((Poly4.const s).mul .a).mul (poly_power 4 .t)
  exact ((factor.mul h₁).add ((Poly4.const (p.I*s)).mul h₂)).add
    (poly_clearing.mul ((Poly4.const (2*p.lam)).mul (poly_power 2 .t)))

theorem poly_direction {f : Physical → ℝ} (hf : Poly4 f) (v : Physical) :
    ∃ g, Poly4 g ∧ ∀ x, ∃ L : Physical →L[ℝ] ℝ, HasFDerivAt f L x ∧ L v = g x := by
  induction hf with
  | const a => exact ⟨_,.const 0,fun x => ⟨_,hasFDerivAt_const a x,rfl⟩⟩
  | a => exact ⟨_,.const v.1,fun x => ⟨_,(hasFDerivAt_id x).fst,rfl⟩⟩
  | t => exact ⟨_,.const v.2.1,fun x => ⟨_,(hasFDerivAt_id x).snd.fst,rfl⟩⟩
  | b => exact ⟨_,.const v.2.2.1,fun x => ⟨_,(hasFDerivAt_id x).snd.snd.fst,rfl⟩⟩
  | r => exact ⟨_,.const v.2.2.2,fun x => ⟨_,(hasFDerivAt_id x).snd.snd.snd,rfl⟩⟩
  | add _ _ ih ik =>
    obtain ⟨_,h,u⟩ := ih
    obtain ⟨_,k,w⟩ := ik
    refine ⟨_,h.add k,fun x => ?_⟩
    obtain ⟨_,d,e⟩ := u x
    obtain ⟨_,d',e'⟩ := w x
    exact ⟨_,d.add d',by simp [e,e']⟩
  | sub _ _ ih ik =>
    obtain ⟨_,h,u⟩ := ih
    obtain ⟨_,k,w⟩ := ik
    refine ⟨_,h.sub k,fun x => ?_⟩
    obtain ⟨_,d,e⟩ := u x
    obtain ⟨_,d',e'⟩ := w x
    exact ⟨_,d.sub d',by simp [e,e']⟩
  | mul hf hg ih ik =>
    obtain ⟨_,h,u⟩ := ih
    obtain ⟨_,k,w⟩ := ik
    refine ⟨_,(hf.mul k).add (hg.mul h),fun x => ?_⟩
    obtain ⟨_,d,e⟩ := u x
    obtain ⟨_,d',e'⟩ := w x
    exact ⟨_,d.mul d',by simp [e,e']⟩

theorem poly_parts {f : Physical → ℝ} (hf : Poly4 f) :
    Poly4 (part₁ f) ∧ Poly4 (part₂ f) ∧ Poly4 (part₃ f) ∧ Poly4 (part₄ f) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨g,h,k⟩ := poly_direction hf (1,0,0,0)
    have he : part₁ f = g := by
      funext x
      obtain ⟨_,d,e⟩ := k x
      exact (part_values d).1.trans e
    rwa [he]
  · obtain ⟨g,h,k⟩ := poly_direction hf (0,1,0,0)
    have he : part₂ f = g := by
      funext x
      obtain ⟨_,d,e⟩ := k x
      exact (part_values d).2.1.trans e
    rwa [he]
  · obtain ⟨g,h,k⟩ := poly_direction hf (0,0,1,0)
    have he : part₃ f = g := by
      funext x
      obtain ⟨_,d,e⟩ := k x
      exact (part_values d).2.2.1.trans e
    rwa [he]
  · obtain ⟨g,h,k⟩ := poly_direction hf (0,0,0,1)
    have he : part₄ f = g := by
      funext x
      obtain ⟨_,d,e⟩ := k x
      exact (part_values d).2.2.2.trans e
    rwa [he]

theorem polynomial_system (p : Parameters) (s u : ℝ) (c d : CornerCode) :
    let N := numerator p s c d
    Poly4 (fun x => x.1 * part₁ N x - 3*N x) ∧ Poly4 (fun x => x.2.1 * part₂ N x - 5*N x) ∧
    Poly4 (part₃ N) ∧ Poly4 (part₄ N) ∧ Poly4 (fun x => N x - u*clearing x) := by
  have h := poly_numerator p s c d
  obtain ⟨ha,ht,v,w⟩ := poly_parts h
  exact ⟨(.sub (.mul .a ha) (.mul (.const 3) h)),(.sub (.mul .t ht) (.mul (.const 5) h)),
    v,w,h.sub ((Poly4.const u).mul poly_clearing)⟩

#print axioms branch_scale
#print axioms clearedPiece
#print axioms cleared_piece_eq
#print axioms clearing
#print axioms numerator
#print axioms numerator_eq
#print axioms part₁
#print axioms part₂
#print axioms part₃
#print axioms part₄
#print axioms Equations
#print axioms clearing_positive
#print axioms part_values
#print axioms parts_zero
#print axioms clearing_derivatives
#print axioms product_parts
#print axioms equations_iff
#print axioms SystemIndex
#print axioms systemSign
#print axioms systems
#print axioms seventy_two
#print axioms listed_system
#print axioms SystemRoot
#print axioms Covered
#print axioms stationary_iff
#print axioms root_realized
#print axioms covered_iff
#print axioms winner_covered
#print axioms Poly4
#print axioms poly_power
#print axioms poly_branch
#print axioms poly_piece
#print axioms poly_clearing
#print axioms poly_numerator
#print axioms poly_direction
#print axioms poly_parts
#print axioms polynomial_system

end
end MaisO51
