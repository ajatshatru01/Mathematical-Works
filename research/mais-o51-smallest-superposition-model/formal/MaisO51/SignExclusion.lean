import MaisO51.BiasComparison

/-! The sign clause of WinnerTarget for both importance orders. -/
namespace MaisO51
noncomputable section

variable {p : Parameters} {z : Config}

theorem off_axis_budget (hp : Admissible p) (hz : ¬ Axis z)
    (hl : loss p z ≤ axisValue p.S p.I) :
    scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ +
      scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ < vVal p.S := by
  have hm : 0 < min 1 p.I := lt_min zero_lt_one hp.1.2.2
  have ht : 0 < (z.w₁*z.w₂)^2 := sq_pos_of_ne_zero hz
  have hpen := mul_pos (mul_pos (show (0:ℝ) < 2 by norm_num) hp.2) ht
  rw [loss_scalar p hp.1.1 hp.1.2.1,axisValue] at hl
  rw [cross_square,← mul_assoc (2*p.lam)] at hpen
  apply lt_of_mul_lt_mul_left _ hm.le
  rw [mul_add]
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left 1 p.I)
    (scalar_nonneg p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 p.I)
    (scalar_nonneg p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂)
  linarith only [hl,hpen,h₁,h₂]

theorem winner_bias_min (hp : Admissible p) (hw : Winner p z) :
    BiasMin p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ ∧ BiasMin p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ := by
  have h := loss_scalar p hp.1.1 hp.1.2.1
  constructor
  · intro r
    have he := hw {z with b₁ := r}
    simp only [h] at he
    linarith only [he]
  · intro r
    have he := hw {z with b₂ := r}
    simp only [h] at he
    apply le_of_mul_le_mul_left _ hp.1.2.2
    linarith only [he]

theorem affine_pair_floor (hp : Admissible p) (ht : 0 < z.w₁*z.w₂)
    (hb : 0 ≤ z.b₁) (hd : 0 ≤ z.b₂) :
    vVal p.S ≤ scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁ +
      scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ := by
  have ha := sq_pos_of_ne_zero (left_ne_zero_of_mul ht.ne')
  have hc := sq_pos_of_ne_zero (right_ne_zero_of_mul ht.ne')
  rw [positive_affine hp.1.1 hp.1.2.1 ha ht hb,positive_affine hp.1.1 hp.1.2.1 hc ht hd]
  have hv := (vVal_bounds hp.1.1 hp.1.2.1).1.le
  have e : (1-z.w₁^2)^2+(z.w₁*z.w₂)^2 + ((1-z.w₂^2)^2+(z.w₁*z.w₂)^2) =
      1+(1-z.w₁^2-z.w₂^2)^2 := by ring
  rw [add_add_add_comm,← add_mul,e,add_mul,one_mul]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hv))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem positive_trial (hp : Admissible p) (ht : 0 < z.w₁*z.w₂)
    (hl : loss p z ≤ axisValue p.S p.I)
    (h₁ : BiasMin p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁)
    (h₂ : BiasMin p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂) :
    ∃ b d, loss p ⟨z.w₁,-z.w₂,b,d⟩ < loss p z := by
  obtain ⟨v₁,v₂⟩ := sublevel_errors hp z hl
  have ha := sq_pos_of_ne_zero (left_ne_zero_of_mul ht.ne')
  have hc := sq_pos_of_ne_zero (right_ne_zero_of_mul ht.ne')
  obtain ⟨b,hb,sb⟩ := positive_bias_comparison hp.1.1 hp.1.2.1 ha ht h₁ v₁
  obtain ⟨d,hd,sd⟩ := positive_bias_comparison hp.1.1 hp.1.2.1 hc ht h₂ v₂
  have neg : z.b₁ < 0 ∨ z.b₂ < 0 := by
    by_contra! h
    exact (not_le.mpr (off_axis_budget hp ht.ne' hl)) (affine_pair_floor hp ht h.1 h.2)
  refine ⟨b,d,?_⟩
  simp only [loss_scalar p hp.1.1 hp.1.2.1,mul_neg,neg_sq]
  refine add_lt_add_of_lt_of_le ?_ le_rfl
  rcases neg with h | h
  · exact add_lt_add_of_lt_of_le (sb h) (mul_le_mul_of_nonneg_left hd hp.1.2.2.le)
  · exact add_lt_add_of_le_of_lt hb (mul_lt_mul_of_pos_left (sd h) hp.1.2.2)

theorem winner_sign (hp : Admissible p) (hw : Winner p z) (hz : ¬ Axis z) :
    z.w₁ * z.w₂ < 0 := by
  rcases lt_or_gt_of_ne (show z.w₁*z.w₂ ≠ 0 from hz) with h | h
  · exact h
  obtain ⟨h₁,h₂⟩ := winner_bias_min hp hw
  obtain ⟨b,d,he⟩ := positive_trial hp h (winner_sublevel hp hw) h₁ h₂
  exact False.elim ((not_le.mpr he) (hw ⟨z.w₁,-z.w₂,b,d⟩))

/-- This includes both residual chambers, their interface and either signal order.
No upper bound on the sparsity or coupled lower bound for the other signal is needed. -/
theorem residual_sign_trial {S a t b : ℝ} (h0 : 0 < S) (h1 : S < 1)
    (ha : 0 < a) (ht : 0 < t) (hb : -a < b) (hn : b < 0) (hm : BiasMin S a t b) :
    ∃ d, b < d ∧ d < b+t ∧ scalarLoss S a (-t) d < scalarLoss S a t b := by
  obtain ⟨d,hd,hk,hr,e⟩ := matched_endpoint h0 h1 ha ht hm hb
  exact ⟨d,hd,hr,(compare_windows h0 h1 ha ht hb hd hk hr e).2 hn⟩

#print axioms off_axis_budget
#print axioms winner_bias_min
#print axioms affine_pair_floor
#print axioms positive_trial
#print axioms winner_sign
#print axioms residual_sign_trial

end
end MaisO51
