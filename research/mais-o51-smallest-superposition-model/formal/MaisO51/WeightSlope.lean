import MaisO51.NoiseSlope

/-! The signal/interference direction at a stationary bias, including both seams. -/
namespace MaisO51
open Filter Topology
noncomputable section

variable {S a t b : ℝ}

def signalSlope (S a t b : ℝ) := deriv (fun u => scalarLoss S u (-t) b) a

def noiseSlope (S a t b : ℝ) := deriv (fun u => scalarLoss S a (-u) b) t

def ownSlope (S a t b : ℝ) := 2*a*signalSlope S a t b + t*noiseSlope S a t b

theorem slope_coordinates (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (he : BiasBalance S a t b) {L : ScalarPoint →L[ℝ] ℝ}
    (h : HasFDerivAt (scalarAt S) L (a,-t,b)) (v : ScalarPoint) :
    L v = v.1 * signalSlope S a t b - v.2.1 * noiseSlope S a t b := by
  have e₁ : signalSlope S a t b = L (1,0,0) :=
    (h.comp_hasDerivAt (f := fun u : ℝ => (u,-t,b)) a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a (-t,b)))).deriv
  have e₂ : noiseSlope S a t b = L (0,-1,0) :=
    (h.comp_hasDerivAt (f := fun u : ℝ => (a,-u,b)) t ((hasDerivAt_const t a).prodMk
      ((hasDerivAt_id' t).neg.prodMk (hasDerivAt_const t b)))).deriv
  have hb : HasDerivAt (scalarLoss S a (-t)) (L (0,0,1)) b :=
    h.comp_hasDerivAt (f := fun u : ℝ => (a,-t,u)) b ((hasDerivAt_const b a).prodMk
      ((hasDerivAt_const b (-t)).prodMk (hasDerivAt_id' b)))
  have e₃ : L (0,0,1) = 0 := (hb.unique (negative_bias_deriv h0 h1 ha ht b)).trans he
  have eq : v = v.1 • ((1,0,0):ScalarPoint) + (-v.2.1) • ((0,-1,0):ScalarPoint) +
      v.2.2 • ((0,0,1):ScalarPoint) := by ext <;> simp
  conv_lhs => rw [eq]
  rw [map_add,map_add,map_smul,map_smul,map_smul,e₃,e₁,e₂]
  simp only [smul_eq_mul]
  ring

theorem scaled_slope (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (he : BiasBalance S a t b) :
    HasDerivAt (fun r => scalarLoss S (a*r^2) (-(t*r)) b) (ownSlope S a t b) 1 ∧
    HasDerivAt (fun r => scalarLoss S a (-(t*r)) b) (t*noiseSlope S a t b) 1 := by
  have hv := ((closed_extensions (x := (a,-t,b)) h0 h1 ha (neg_ne_zero.mpr ht.ne')).1.differentiableAt
    le_rfl).hasFDerivAt
  let L := fderiv ℝ (scalarAt S) (a,-t,b)
  have hi := hasDerivAt_id' (1:ℝ)
  have k : HasDerivAt (fun r => -(t*r)) (-t) 1 := by simpa using (hi.const_mul t).neg
  have j : HasDerivAt (fun r => a*r^2) (2*a) 1 := by
    convert (hi.pow 2).const_mul a using 1
    norm_num
    ring
  constructor
  · have h : HasFDerivAt (scalarAt S) L (a*1^2,-(t*1),b) := by simpa using hv
    have d := h.comp_hasDerivAt 1 (j.prodMk (k.prodMk (hasDerivAt_const 1 b)))
    have e : L (2*a,-t,0) = ownSlope S a t b := by
      unfold L
      rw [slope_coordinates h0 h1 ha ht he hv,ownSlope]
      ring
    rw [e] at d
    exact d
  · have h : HasFDerivAt (scalarAt S) L (a,-(t*1),b) := by simpa using hv
    have d := h.comp_hasDerivAt 1 ((hasDerivAt_const 1 a).prodMk (k.prodMk (hasDerivAt_const 1 b)))
    have e : L (0,-t,0) = t*noiseSlope S a t b := by
      unfold L
      rw [slope_coordinates h0 h1 ha ht he hv]
      ring
    rw [e] at d
    exact d

def scaledPath (a t b r : ℝ) : ScalarPoint := (a*r^2,-(t*r),(a+b)*r-a*r^2)

def scaleMass (S a t h u : ℝ) :=
  S*qVal S*h^3/(3*a^2) + qVal S^2*(h^4-u^4)/(12*t*a^2)

def scaleOffset (S a t h u : ℝ) :=
  qVal S/3 - S*qVal S*h^2/a - qVal S^2*(h^3-u^3)/(3*t*a)

set_option maxHeartbeats 1600000 in
theorem scale_formula (S b : ℝ) (ha : 0 < a) (ht : 0 < t) (e : Bool) {r : ℝ} (hr : r ≠ 0) :
    let u := if e then a+b-t else 0
    chamberLoss S ⟨false,true,false,e⟩ (scaledPath a t b r) =
      scaleOffset S a t (a+b) u + (a*r+1/r)*scaleMass S a t (a+b) u := by
  cases e <;>
    norm_num [chamberLoss,lossFormula,momentFormula,momentSlope,branchTable,codeAt,branchPower,
      scaledPath,scaleMass,scaleOffset] <;>
    field_simp <;> ring

theorem scale_mass_pos (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ a+b) :
    0 < scaleMass S a t (a+b) u := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  have h : 0 < a+b := by linarith
  have hd : 0 ≤ (a+b)^4-u^4 := sub_nonneg.mpr (pow_le_pow_left₀ hl hu 4)
  unfold scaleMass
  positivity

theorem nonpositive_direction (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (he : BiasBalance S a t b) (hn : b ≤ 0) : 0 < ownSlope S a t b := by
  have hlarge : 1 < a := by
    have k := (bias_window h0 h1 ha ht hb he).1
    by_contra! h
    rw [bestShift,if_pos h] at k
    have hm : 0 < muVal S := half_pos (sub_pos.mpr h1)
    linarith [mul_nonneg (sub_nonneg.mpr h) hm.le]
  let e := decide (0 ≤ a+b-t)
  let u := if e then a+b-t else 0
  let c : CornerCode := ⟨false,true,false,e⟩
  have hu : 0 ≤ u ∧ u ≤ a+b := by
    unfold u e
    simp only [decide_eq_true_eq]
    split <;> constructor <;> linarith
  have hc : closedChamber c a (-t) b := by
    refine ⟨hn,show 0 ≤ b+a by linarith,show b+ -t ≤ 0 by linarith,?_⟩
    simp only [closedSide,c,e,decide_eq_true_eq]
    split <;> linarith
  obtain ⟨_,_,_,L,hk,hL⟩ := chamber_match (x := (a,-t,b)) h0 h1 ha.ne' (neg_ne_zero.mpr ht.ne') hc
  have hp : scaledPath a t b 1 = (a,-t,b) := by simp [scaledPath]
  have hi := hasDerivAt_id' (1:ℝ)
  have j : HasDerivAt (fun r => a*r^2) (2*a) 1 := by
    convert (hi.pow 2).const_mul a using 1
    norm_num
    ring
  have k : HasDerivAt (fun r => -(t*r)) (-t) 1 := by simpa using (hi.const_mul t).neg
  have dp : HasDerivAt (scaledPath a t b) (2*a,-t,(a+b)*1-2*a) 1 :=
    j.prodMk (k.prodMk ((hi.const_mul (a+b)).sub j))
  rw [← hp] at hk
  have dh := hk.comp_hasDerivAt 1 dp
  have df := ((((hi.const_mul a).add ((hasDerivAt_const (1:ℝ) (1:ℝ)).div hi one_ne_zero)).mul_const
    (scaleMass S a t (a+b) u)).const_add (scaleOffset S a t (a+b) u))
  have dg := df.congr_of_eventuallyEq (f₁ := chamberLoss S c ∘ scaledPath a t b)
    (by filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with r hr
        exact scale_formula S b ha ht e (show 0 < r from hr).ne')
  have eq := dh.unique dg
  rw [slope_coordinates h0 h1 ha ht he hL] at eq
  have pos := mul_pos (sub_pos.mpr hlarge) (scale_mass_pos h0 h1 ha ht hb hu.1 hu.2)
  unfold ownSlope
  norm_num at eq
  linarith only [eq,pos]

def OptimalRow (S a t b : ℝ) : Prop :=
  0 < a ∧ -a < b ∧ BiasBalance S a t b ∧ 0 < noiseSlope S a t b

def WinningRow (S a t b : ℝ) : Prop :=
  OptimalRow S a t b ∧ ownSlope S a t b < 0 ∧ signalSlope S a t b < 0 ∧ 0 < b

theorem optimal_row (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hv : scalarLoss S a (-t) b ≤ vVal S) (hm : BiasMin S a (-t) b) :
    OptimalRow S a t b := by
  have hb := live_of_budget h0 h1 ha ht hv
  have he := optimal_balance h0 h1 ha ht hm
  exact ⟨ha,hb,he,interference_positive h0 h1 ha ht hb he⟩

theorem winning_row (h0 : 0 < S) (h1 : S < 1) (ht : 0 < t) (h : OptimalRow S a t b)
    (hn : ownSlope S a t b < 0) : WinningRow S a t b := by
  obtain ⟨ha,hb,he,hp⟩ := h
  refine ⟨⟨ha,hb,he,hp⟩,hn,?_,?_⟩
  · unfold ownSlope at hn
    exact neg_of_mul_neg_right (by linarith only [hn,mul_pos ht hp] :
      2*a*signalSlope S a t b < 0) (by positivity)
  · by_contra! hk
    exact hn.asymm (nonpositive_direction h0 h1 ha ht hb he hk)

variable {p : Parameters} {z : Config}

theorem weight_equations (hp : Admissible p) (hw : Winner p z)
    (ht : 0 < t) (hz : z.w₁*z.w₂ = -t)
    (u : OptimalRow p.S (z.w₁^2) t z.b₁) (v : OptimalRow p.S (z.w₂^2) t z.b₂) :
    ownSlope p.S (z.w₁^2) t z.b₁ + p.I*(t*noiseSlope p.S (z.w₂^2) t z.b₂) +
      4*p.lam*t^2 = 0 ∧
    t*noiseSlope p.S (z.w₁^2) t z.b₁ + p.I*ownSlope p.S (z.w₂^2) t z.b₂ +
      4*p.lam*t^2 = 0 := by
  obtain ⟨a,b⟩ := scaled_slope hp.1.1 hp.1.2.1 u.1 ht u.2.2.1
  obtain ⟨c,d⟩ := scaled_slope hp.1.1 hp.1.2.1 v.1 ht v.2.2.1
  have pen : HasDerivAt (fun r => 2*p.lam*(t*r)^2) (4*p.lam*t^2) 1 := by
    convert (((hasDerivAt_id' (1:ℝ)).const_mul t).pow 2).const_mul (2*p.lam) using 1
    norm_num
    ring
  have val : ∀ y, loss p y = scalarLoss p.S (y.w₁^2) (y.w₁*y.w₂) y.b₁ +
      p.I*scalarLoss p.S (y.w₂^2) (y.w₁*y.w₂) y.b₂ + 2*p.lam*(y.w₁*y.w₂)^2 := by
    intro y
    rw [loss_scalar p hp.1.1 hp.1.2.1,cross_square,mul_assoc (2*p.lam)]
  constructor
  · apply IsLocalMin.hasDerivAt_eq_zero _ ((a.add (d.const_mul p.I)).add pen)
    apply Eventually.of_forall
    intro r
    have k := hw {z with w₁ := z.w₁*r}
    simp only [val,show z.w₁*r*z.w₂ = -(t*r) by rw [mul_right_comm,hz,neg_mul],
      hz,mul_pow,neg_sq] at k
    simpa only [one_pow,mul_one,mul_pow] using k
  · apply IsLocalMin.hasDerivAt_eq_zero _ ((b.add (c.const_mul p.I)).add pen)
    apply Eventually.of_forall
    intro r
    have k := hw {z with w₂ := z.w₂*r}
    simp only [val,show z.w₁*(z.w₂*r) = -(t*r) by rw [← mul_assoc,hz,neg_mul],
      hz,mul_pow,neg_sq] at k
    simpa only [one_pow,mul_one,mul_pow] using k

theorem winner_rows (hp : Admissible p) (hw : Winner p z)
    (ht : 0 < t) (hz : z.w₁*z.w₂ = -t) :
    WinningRow p.S (z.w₁^2) t z.b₁ ∧ WinningRow p.S (z.w₂^2) t z.b₂ ∧
    z.w₁^2*signalSlope p.S (z.w₁^2) t z.b₁ =
      p.I*(z.w₂^2*signalSlope p.S (z.w₂^2) t z.b₂) := by
  have ne : z.w₁*z.w₂ ≠ 0 := hz ▸ neg_ne_zero.mpr ht.ne'
  have m := winner_bias_min hp hw
  have k := sublevel_errors hp z (winner_sublevel hp hw)
  rw [hz] at m k
  have u := optimal_row hp.1.1 hp.1.2.1 (sq_pos_of_ne_zero (left_ne_zero_of_mul ne)) ht k.1 m.1
  have v := optimal_row hp.1.1 hp.1.2.1 (sq_pos_of_ne_zero (right_ne_zero_of_mul ne)) ht k.2 m.2
  obtain ⟨h,g⟩ := weight_equations hp hw ht hz u v
  have hpen : 0 < 4*p.lam*t^2 := mul_pos (mul_pos (by norm_num) hp.2) (pow_pos ht 2)
  refine ⟨winning_row hp.1.1 hp.1.2.1 ht u ?_,winning_row hp.1.1 hp.1.2.1 ht v ?_,?_⟩
  · linarith only [h,hpen,mul_pos hp.1.2.2 (mul_pos ht v.2.2.2)]
  · apply neg_of_mul_neg_right _ hp.1.2.2.le
    linarith only [g,hpen,mul_pos ht u.2.2.2]
  · unfold ownSlope at h g
    linarith only [h,g]

#print axioms signalSlope
#print axioms noiseSlope
#print axioms ownSlope
#print axioms slope_coordinates
#print axioms scaled_slope
#print axioms scaledPath
#print axioms scaleMass
#print axioms scaleOffset
#print axioms scale_formula
#print axioms scale_mass_pos
#print axioms nonpositive_direction
#print axioms OptimalRow
#print axioms WinningRow
#print axioms optimal_row
#print axioms winning_row
#print axioms weight_equations
#print axioms winner_rows

end
end MaisO51
