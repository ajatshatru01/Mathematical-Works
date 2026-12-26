import MaisO51.RatioBounds

namespace MaisO51
noncomputable section

variable {V : ValuationSubring SeqField}
local notation "v" => V.valuation
local notation "c" => seqConst

theorem mul_small {a b : SeqField} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a*b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (val_nonneg V _) ha).trans_lt hb

theorem small_mul {a b : SeqField} (ha : v a < 1) (hb : v b ≤ 1) :
    v (a*b) < 1 := by rw [mul_comm]; exact mul_small hb ha

theorem inverse_small {r : SeqField} (hr : 1 < v r) : v (r⁻¹) < 1 := by
  rw [map_inv₀]
  exact (inv_lt_one₀ (zero_lt_one.trans hr)).mpr hr

theorem big_ne_zero {r : SeqField} (hr : 1 < v r) : r ≠ 0 :=
  V.valuation.ne_zero_iff.mp (ne_of_gt (zero_lt_one.trans hr))

theorem strong_rescale {F : Type} [Field F] [CharZero F] {r h t s : F}
    (hr : r ≠ 0) (he : chartE .common s r h t = 0) :
    let q := 1-s
    q^2/3*(1+t/r)*(h/r)^3+s*q*(h/r)^2+(-2*r⁻¹)*(h/r)+
      (q*(1-t/r)*r⁻¹+(1+s)*(r⁻¹)^2) = 0 := by
  dsimp only [chartE] at he ⊢
  have hi : r*r⁻¹ = 1 := mul_inv_cancel₀ hr
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] at he ⊢
  linear_combination (r⁻¹)^2 * he - ((1-s)*r⁻¹ + (1-s)^2/3*(h*r⁻¹)^3) * hi

theorem strong_unequal (hc : TrivialOnConstants V) {s : ℂ} (hs : s ≠ 1)
    {r H T : SeqField} (hr : 1 < v r) (ht : v T ≠ v r)
    (e : chartE .common (c s) r H T = 0) : v (H/r) ≤ 1 := by
  let q := 1-s
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  have hn : v (T/r) ≠ 1 := by
    rw [Valuation.map_div]
    exact fun he => ht ((div_eq_one_iff_eq (ne_of_gt (zero_lt_one.trans hr))).mp he)
  have hne : v (1 : SeqField) ≠ v (T/r) := by rw [map_one]; exact hn.symm
  have hmax := V.valuation.map_add_of_distinct_val hne
  rw [map_one] at hmax
  have ha : v (c (q^2/3)*(1+T/r)) = max 1 (v (T/r)) := by
    rw [map_mul,hc _ (div_ne_zero (pow_ne_zero _ hq) (by norm_num)),one_mul,hmax]
  have hx := (inverse_small hr).le
  have h1 := le_max_left (1 : V.ValueGroup) (v (T/r))
  apply cubic_bound (V := V) (a := c (q^2/3)*(1+T/r)) (b := c (s*q))
    (d := c (-2)*r⁻¹) (e := c q*(1-T/r)*r⁻¹+c (1+s)*(r⁻¹)^2)
  · rw [ha]; exact ne_of_gt (zero_lt_one.trans_le h1)
  · rw [ha]; exact (const_bound hc _).trans h1
  · rw [ha]; exact (bounded_mul (const_bound hc _) hx).trans h1
  · rw [ha]
    apply V.valuation.map_add_le _ ((bounded_mul (const_bound hc _) (bounded_pow hx 2)).trans h1)
    rw [map_mul]
    apply le_trans (mul_le_of_le_one_right (val_nonneg V _) hx)
    rw [map_mul]
    apply le_trans (mul_le_of_le_one_left (val_nonneg V _) (const_bound hc q))
    simpa using V.valuation.map_sub 1 (T/r)
  · simp only [q,map_sub,map_add,map_pow,map_div₀,map_mul,map_one,map_neg,map_ofNat]
    exact strong_rescale (big_ne_zero hr) e

theorem weak_mixed_bound (hc : TrivialOnConstants V) {s : ℂ} (hs : s ≠ 1)
    {x K T : SeqField} (hx : v x ≤ 1) (ht : v T ≤ 1)
    (e : chartE .mixed (c s) x K T = 0) : v K ≤ 1 := by
  let q := 1-s
  let b := T*c (q^2)-c (q^2)*x-c 2
  let d := c (q^2/3)*x^2+c q*x+c (2-q)-(c (2*q^2/3)*x+c q)*T
  have hb : v b ≤ 1 :=
    bounded_sub (bounded_sub (bounded_mul ht (const_bound hc _))
      (bounded_mul (const_bound hc _) hx)) (const_bound hc _)
  have hd : v d ≤ 1 :=
    bounded_sub (bounded_add (bounded_add (bounded_mul (const_bound hc _) (bounded_pow hx 2))
      (bounded_mul (const_bound hc _) hx)) (const_bound hc _))
      (bounded_mul (bounded_add (bounded_mul (const_bound hc _) hx) (const_bound hc _)) ht)
  have he : c q*K^2 + b*K + d = 0 := by
    dsimp [chartE] at e
    simp only [b,d,q,map_sub,map_add,map_pow,map_div₀,map_mul,map_one,map_neg,map_ofNat]
    linear_combination e
  by_contra! hk
  have hh := V.valuation.map_add_le (show v (b*K) ≤ v K by
    rw [map_mul]; exact mul_le_of_le_one_left (val_nonneg V _) hb) (hd.trans hk.le)
  rw [show b*K+d = -(c q*K^2) by linear_combination he,Valuation.map_neg,
    map_mul,hc _ (sub_ne_zero.mpr hs.symm),one_mul,map_pow] at hh
  exact (not_le.mpr (lt_self_pow₀ hk (by decide : 1 < (2:ℕ)))) hh

theorem strong_square (hc : TrivialOnConstants V) {s : ℂ} (hs : s ≠ 1) (hs0 : s ≠ 0)
    {r H T : SeqField} (hr : 1 < v r) (ht : v (T/r) ≤ 1) (hy : v (H/r) < 1)
    (e : chartE .common (c s) r H T = 0) : v (H^2/r) ≤ 1 := by
  let q := 1-s
  let a := c (s*q)+c (q^2/3)*(1+T/r)*(H/r)
  have hu : v a = 1 := by
    have hl := mul_small (bounded_mul (const_bound hc (q^2/3))
      (bounded_add (show v (1:SeqField) ≤ 1 by simp) ht)) hy
    have h0 := hc (s*q) (mul_ne_zero hs0 (sub_ne_zero.mpr hs.symm))
    unfold a
    rw [Valuation.map_add_eq_of_lt_left _ (hl.trans_eq h0.symm),h0]
  have hx := (inverse_small hr).le
  have h1 : v (1:SeqField) ≤ 1 := by simp
  have hd := bounded_add (bounded_mul (const_bound hc 2) hy.le)
    (bounded_sub (bounded_mul (const_bound hc q) (bounded_sub ht h1))
      (bounded_mul (const_bound hc (1+s)) hx))
  have he : a*(H^2/r) = c 2*(H/r)+(c q*(T/r-1)-c (1+s)*r⁻¹) := by
    have hi : r*r⁻¹ = 1 := mul_inv_cancel₀ (big_ne_zero hr)
    simp only [a,q,chartE,map_add,map_mul,map_ofNat,map_one,map_sub,map_div₀,map_pow,map_inv₀,
      div_eq_mul_inv,mul_inv_rev,inv_pow] at e ⊢
    linear_combination r⁻¹ * e - ((1-c s)+(1-c s)^2/3*H^3*(r⁻¹)^2) * hi
  rw [← he,map_mul,hu,one_mul] at hd
  exact hd

#print axioms mul_small
#print axioms small_mul
#print axioms inverse_small
#print axioms big_ne_zero
#print axioms strong_rescale
#print axioms strong_unequal
#print axioms weak_mixed_bound
#print axioms strong_square

end
end MaisO51
