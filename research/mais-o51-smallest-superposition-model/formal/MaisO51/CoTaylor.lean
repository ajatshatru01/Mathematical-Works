import MaisO51.CoShape

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_taylor {f g : ℝ → ℝ} {A : ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t ∈ Icc (0:ℝ) 1, ∃ v, HasDerivAt g v t ∧ A ≤ v) :
    f 0 + g 0 + A/2 ≤ f 1 := by
  have hg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : g 0 + A*t ≤ g t := by
    have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) :
        HasDerivAt g (deriv g x) x ∧ A ≤ deriv g x := by
      obtain ⟨v,hv,he⟩ := dg x ⟨hx.1,hx.2.trans ht.2.le⟩
      rw [hv.deriv]
      exact ⟨hv,he⟩
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht.1
      (fun x h => (hd x h).1.continuousAt.continuousWithinAt)
      (fun x h => (hd x (Ioo_subset_Icc_self h)).1)
    rw [sub_zero] at he
    linarith [(eq_div_iff ht.1.ne').mp he,
      mul_le_mul_of_nonneg_right (hd x (Ioo_subset_Icc_self hx)).2 ht.1.le]
  let F := fun t => f t - A*t^2/2
  have hF (t : ℝ) : HasDerivAt F (g t - A*t) t := by
    unfold F
    convert (df t).sub ((((hasDerivAt_id' t).pow 2).const_mul A).div_const 2) using 1
    all_goals ring
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope F (fun t => g t - A*t) zero_lt_one
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => hF t)
  norm_num [F] at he
  linarith [hg x hx]

#print axioms co_taylor

end
end MaisO51
