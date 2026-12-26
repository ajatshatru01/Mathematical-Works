import MaisO51.NoiseSlope

/-! Uniqueness of the live stationary bias and exact affine feasibility. -/
namespace MaisO51
noncomputable section
variable {S a t b d : ℝ}

theorem left_window_order (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (h : b < d) (hd : d < bestShift S a) :
    conditionalLoss S a d ≤ conditionalLoss S a b := by
  rcases lt_or_ge (-a) d with hl | hl
  · exact (conditional_fall h0 h1 ha h hd.le hl).le
  · rw [conditional_dead h0 h1 ha.le hl,conditional_dead h0 h1 ha.le (h.le.trans hl)]

theorem middle_residual_order (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hb : bestShift S a < b) (h : b ≤ d) (hd : d ≤ 0) :
    residual S a b ≤ residual S a d := by
  have hl := (bestShift_active h1 ha).trans hb
  have hq : 0 < qVal S := sub_pos.mpr h1
  have hp := residual_pos h0 h1 ha hb
  rw [residual_middle h0 h1 ha hl.le (h.trans hd)] at hp ⊢
  rw [residual_middle h0 h1 ha (hl.le.trans h) hd]
  have hl' : 0 < a+b := by linarith
  have h₁ := pos_of_mul_pos_right ((div_pos_iff_of_pos_right (by positivity)).mp hp)
    (mul_pos hq hl').le
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hq.le)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) h₁.le
    (mul_nonneg hq.le (by linarith))

theorem right_residual_order (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a)
    (hb : bestShift S a < b) (h : b ≤ d) :
    residual S a b ≤ residual S a d := by
  rcases le_total d 0 with k | k
  · exact middle_residual_order h0 h1 ha hb h k
  rcases le_total 0 b with j | j
  · rw [residual_live h0 h1 ha j,residual_live h0 h1 ha k]
    exact add_le_add h le_rfl
  apply (middle_residual_order h0 h1 ha hb j (le_refl 0)).trans
  rw [residual_live h0 h1 ha (le_refl 0),residual_live h0 h1 ha k]
  exact add_le_add k le_rfl

theorem balance_order (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (hd : -a < d) (eb : BiasBalance S a t b) (ed : BiasBalance S a t d) :
    d ≤ b := by
  by_contra! h
  obtain ⟨l,_,_⟩ := bias_window h0 h1 ha ht hb eb
  obtain ⟨r,k,_⟩ := bias_window h0 h1 ha ht hd ed
  have e := conditional_rise h0 h1 ha l.le r.le h
  have f := left_window_order h0 h1 ha (sub_lt_sub_right h t) k
  have g := right_residual_order h0 h1 ha l h.le
  have hq : 0 < qVal S/t := div_pos (sub_pos.mpr h1) ht
  unfold BiasBalance at eb ed
  linarith only [eb,ed,mul_le_mul_of_nonneg_left g h0.le,
    mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le e (neg_le_neg f)) hq]

theorem balance_unique (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (hd : -a < d) (eb : BiasBalance S a t b) (ed : BiasBalance S a t d) :
    b = d :=
  le_antisymm (balance_order h0 h1 ha ht hd hb ed eb) (balance_order h0 h1 ha ht hb hd eb ed)

def affineCenter (S a t : ℝ) : ℝ := muVal S*(1-a+t)

theorem affine_balance (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (h : t ≤ b) : BiasBalance S a t b ↔ b = affineCenter S a t := by
  unfold BiasBalance
  rw [residual_live h0 h1 ha (ht.le.trans h),conditional_live h0 h1 ha.le (ht.le.trans h),
    conditional_live h0 h1 ha.le (sub_nonneg.mpr h)]
  have e : S*(2*(b+(a-1)*muVal S)) + qVal S/t *
      ((1-a)^2*vVal S+(b-(1-a)*muVal S)^2 -
        ((1-a)^2*vVal S+(b-t-(1-a)*muVal S)^2)) = 2*(b-affineCenter S a t) := by
    unfold affineCenter muVal qVal
    field_simp
    ring
  rw [e]
  constructor <;> intro h <;> linarith

theorem affine_iff (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : -a < b) (he : BiasBalance S a t b) :
    t ≤ b ↔ t ≤ affineCenter S a t := by
  constructor
  · intro h
    exact ((affine_balance h0 h1 ha ht h).mp he) ▸ h
  · intro h
    have e := (affine_balance h0 h1 ha ht h).mpr rfl
    rw [balance_unique h0 h1 ha ht hb (by linarith : -a < affineCenter S a t) he e]
    exact h

set_option maxHeartbeats 1200000 in
theorem affine_floor (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (h : t ≤ b) (he : BiasBalance S a t b) :
    scalarLoss S a (-t) b = ((1-a)^2+t^2)*vVal S := by
  have hc : closedChamber ⟨true,true,true,true⟩ a (-t) b :=
    ⟨ht.le.trans h,show 0 ≤ b+a by linarith,show 0 ≤ b+ -t by linarith,
      show 0 ≤ b+a+ -t by linarith⟩
  have e := (chamber_match (x := (a,-t,b)) h0 h1 ha.ne' (neg_ne_zero.mpr ht.ne') hc).1
  change scalarAt S (a,-t,b) = _
  rw [← e,(affine_balance h0 h1 ha ht h).mp he]
  norm_num [chamberLoss,lossFormula,momentFormula,momentSlope,branchTable,codeAt,branchPower,
    affineCenter,vVal,muVal,qVal]
  field_simp
  ring

#print axioms left_window_order
#print axioms middle_residual_order
#print axioms right_residual_order
#print axioms balance_order
#print axioms balance_unique
#print axioms affineCenter
#print axioms affine_balance
#print axioms affine_iff
#print axioms affine_floor

end
end MaisO51
