import MaisO51.Dominance

namespace MaisO51
noncomputable section

variable {V : ValuationSubring SeqField}
local notation "v" => V.valuation
local notation "c" => seqConst

theorem strong_A_expansion {F : Type} [Field F] [CharZero F] (s r h : F) :
    let q := 1-s
    chartA .common s r h = q/3*r^2-q*r*h+q*(1+s)/2*r-s*q/3*h^3+h^2-
      (1+s)*h+(2*s+1)/3-q^2/12*h^4/r := by
  simp only [chartA,commonA,affineA,offset,rowVariance,div_eq_mul_inv,mul_inv_rev]
  ring

theorem strong_B_expansion {F : Type} [Field F] [CharZero F] (s r h : F) :
    let q := 1-s
    chartB .common s r h = 2*q/3*r-q*h+q*(1+s)/2+q^2/12*h^4/r^2 := by
  simp only [chartB,commonB,affineB,offset,rowVariance,div_eq_mul_inv,mul_inv_rev]
  ring

theorem small_ratio_A (hc : TrivialOnConstants V) {s : ℂ}
    {r H : SeqField} (hr : 1 < v r) (hy : v (H/r) < 1) (hb : v (H^2/r) ≤ 1) :
    v (chartA .common (c s) r H/r^2 - c ((1-s)/3)) < 1 := by
  let q := 1-s
  have hn := big_ne_zero hr
  have hx := inverse_small hr
  have h2 := small_mul hy hy.le
  have he : chartA .common (c s) r H/r^2 - c ((1-s)/3) =
      c (q*(1+s)/2)*r⁻¹ - c q*(H/r) - c (s*q/3)*(H^2/r)*(H/r) +
      (H/r)*(H/r) - c (1+s)*(H/r)*r⁻¹ +
      c ((2*s+1)/3)*r⁻¹*r⁻¹ - c (q^2/12)*(H^2/r)*((H/r)*(H/r)) := by
    rw [strong_A_expansion]
    simp only [q,map_add,map_sub,map_mul,map_pow,map_one,map_div₀,map_ofNat]
    have hi : r*r⁻¹ = 1 := mul_inv_cancel₀ hn
    simp only [div_eq_mul_inv,inv_pow]
    linear_combination ((1-c s)/3*(r*r⁻¹+1)-(1-c s)*H*r⁻¹+
      (1-c s)*(1+c s)/2*r⁻¹) * hi
  rw [he]
  exact V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (V.valuation.map_add_lt (V.valuation.map_sub_lt
      (V.valuation.map_sub_lt (mul_small (const_bound hc _) hx) (mul_small (const_bound hc _) hy))
      (mul_small (bounded_mul (const_bound hc _) hb) hy)) h2)
    (mul_small (bounded_mul (const_bound hc _) hy.le) hx))
    (mul_small (bounded_mul (const_bound hc _) hx.le) hx))
    (mul_small (bounded_mul (const_bound hc _) hb) h2)

theorem small_ratio_B (hc : TrivialOnConstants V) {s : ℂ}
    {r H : SeqField} (hr : 1 < v r) (hy : v (H/r) < 1) (hb : v (H^2/r) ≤ 1) :
    v (chartB .common (c s) r H/r - c (2*((1-s)/3))) < 1 := by
  let q := 1-s
  have hx := inverse_small hr
  have he : chartB .common (c s) r H/r - c (2*((1-s)/3)) =
      c (q*(1+s)/2)*r⁻¹ - c q*(H/r) + c (q^2/12)*(H^2/r)*((H/r)*(H/r)) := by
    rw [strong_B_expansion]
    simp only [q,map_add,map_sub,map_mul,map_pow,map_one,map_div₀,map_ofNat]
    have hi : r*r⁻¹ = 1 := mul_inv_cancel₀ (big_ne_zero hr)
    simp only [div_eq_mul_inv,inv_pow]
    linear_combination (2*(1-c s)/3) * hi
  rw [he]
  exact V.valuation.map_add_lt (V.valuation.map_sub_lt
    (mul_small (const_bound hc _) hx) (mul_small (const_bound hc _) hy))
    (mul_small (bounded_mul (const_bound hc _) hb) (small_mul hy hy.le))

theorem small_contradiction (hc : TrivialOnConstants V) {d C : ℂ}
    (hd : d ≠ 0) (hne : C ≠ d) {t : SeqField} (ht : v t ≤ 1)
    (hp : v (c d - c C*t^2) < 1) (hq : v (c (2*d) - c (2*C)*t) < 1) : False := by
  have h2 := mul_small (const_bound hc C) hp
  have h3 := bounded_add (const_bound hc d) (bounded_mul (const_bound hc C) ht)
  have hu := V.valuation.map_sub_lt (mul_small (const_bound hc 2) h2) (mul_small h3 hq)
  rw [show c 2 * (c C*(c d-c C*t^2)) - (c d+c C*t)*(c (2*d)-c (2*C)*t) =
    c (2*d*(C-d)) by simp only [map_sub,map_mul,map_ofNat]; ring,
    hc _ (mul_ne_zero (mul_ne_zero (by norm_num) hd) (sub_ne_zero.mpr hne))] at hu
  exact lt_irrefl _ hu

theorem exclude_small (hc : TrivialOnConstants V) {s w L m : ℂ}
    {r H K T : SeqField} {i : WeakKind}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hne : (1+w)*(1-s)/3-m ≠ (1-s)/3)
    (hr : 1 < v r) (ht : v (T/r) ≤ 1) (hy : v (H/r) < 1)
    (ha : v (chartA i (c s) (1/r) K/r^2) < 1)
    (hb : 1 < v T → v (chartB i (c s) (1/r) K/r) < 1)
    (e : StationaryLevel i (c s) (c w) (c L) (c m) r H K T) : False := by
  let C := (1+w)*(1-s)/3-m
  let d := (1-s)/3
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.symm) (by norm_num)
  have hx := inverse_small hr
  obtain ⟨u,_,p,q⟩ := e
  have hu := strong_square hc hs hs0 hr ht hy u
  have hA := small_ratio_A (s := s) hc hr hy hu
  have hB := small_ratio_B (s := s) hc hr hy hu
  have hp : v (c d - c C*(T/r)^2) < 1 := by
    have he : c d - c C*(T/r)^2 =
        0 - ((chartA .common (c s) r H/r^2 - c d) +
        c w*(chartA i (c s) (1/r) K/r^2) + c (2*L)*(r⁻¹*r⁻¹)) := by
      simp only [C,map_add,map_sub,map_one,map_ofNat,map_mul,map_div₀,div_eq_mul_inv,inv_pow,
        map_inv₀] at p ⊢
      linear_combination (r⁻¹)^2 * p
    rw [he,zero_sub,Valuation.map_neg]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt hA (mul_small (const_bound hc _) ha))
      (mul_small (const_bound hc _) (small_mul hx hx.le))
  have ht' : 1 < v T := by
    by_contra! h
    have ht0 : v (T/r) < 1 := by rw [div_eq_mul_inv]; exact mul_small h hx
    have ht2 : v (c C*(T/r)^2) < 1 := by
      rw [pow_two]
      exact mul_small (const_bound hc _) (small_mul ht0 ht)
    have hz := V.valuation.map_add_lt hp ht2
    rw [sub_add_cancel,hc d hd] at hz
    exact lt_irrefl _ hz
  apply small_contradiction hc hd hne ht hp
  have eq : c (2*d) - c (2*C)*(T/r) =
      0 - ((chartB .common (c s) r H/r - c (2*d)) + c w*(chartB i (c s) (1/r) K/r)) := by
    simp only [C,map_add,map_sub,map_one,map_ofNat,map_mul,map_div₀,div_eq_mul_inv,
      map_inv₀] at q ⊢
    linear_combination r⁻¹ * q
  rw [eq,zero_sub,Valuation.map_neg]
  exact V.valuation.map_add_lt hB (mul_small (const_bound hc _) (hb ht'))

def remainderStrong {F : Type} [Field F] (s w L m r H T A B : F) :=
  let q := 1-s
  let d := q/3
  let f := q*(1+s)/2
  let C := (1+w)*q/3-m
  d*r^2 - q*r*H + 2*f*r + H^2 - 2*(1+s)*H + (2*s+1+6*L) +
    3*q*T*H + (2*C-8*d)*r*T - 4*f*T + 3*w*A - w*(r+4*T)*B

theorem remove_quartic {F : Type} [Field F] [CharZero F]
    {s w L m r H K T : F} {i : WeakKind} (hr : r ≠ 0)
    (e : StationaryLevel i s w L m r H K T) :
    remainderStrong s w L m r H T (chartA i s (1/r) K) (chartB i s (1/r) K) +
      5*((1+w)*(1-s)/3-m)*T^2 = 0 := by
  obtain ⟨u,_,p,q⟩ := e
  rw [strong_A_expansion] at p
  rw [strong_B_expansion] at q
  dsimp only [chartE] at u
  unfold remainderStrong
  dsimp only
  have hi := mul_inv_cancel₀ hr
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] at p q u ⊢
  linear_combination 3*p + H*u - (r+4*T)*q - 3*(1-s)^2/12*H^4*r⁻¹ * hi

set_option maxHeartbeats 1800000 in
theorem small_product_sum (hc : TrivialOnConstants V) {s w L m : ℂ}
    {r H T A B : SeqField} (hr : v (r/T) < 1) (hh : v (H/T) < 1)
    (ht : 1 < v T) (ha : v A ≤ 1) (hb : v B ≤ 1) :
    v (remainderStrong (c s) (c w) (c L) (c m) r H T A B / T^2) < 1 := by
  let q := 1-s
  let d := q/3
  let f := q*(1+s)/2
  let C := (1+w)*q/3-m
  let x := r/T
  let y := H/T
  let z := T⁻¹
  have hz := inverse_small ht
  have he : remainderStrong (c s) (c w) (c L) (c m) r H T A B / T^2 =
      c d*x*x - c q*x*y + c (2*f)*x*z + y*y - c (2*(1+s))*y*z +
      c (2*s+1+6*L)*z*z + c (3*q)*y + c (2*C-8*d)*x - c (4*f)*z +
      c (3*w)*A*z*z - c w*(x+c 4)*B*z := by
    simp only [remainderStrong,x,y,z,d,q,C,f,map_add,map_sub,map_mul,map_ofNat,
      map_one,map_div₀,map_pow,map_inv₀,div_eq_mul_inv,inv_pow]
    have hi := mul_inv_cancel₀ (big_ne_zero ht)
    linear_combination ((3*(1-c s)*H+(2*((1+c w)*(1-c s)/3-c m)-8*((1-c s)/3))*r-
      4*((1-c s)*(1+c s)/2)-c w*4*B)*T⁻¹) * hi
  rw [he]
  have hx : v x < 1 := hr
  have hy : v y < 1 := hh
  have hu : v z < 1 := hz
  repeat' first
    | assumption
    | apply V.valuation.map_add_lt
    | apply V.valuation.map_sub_lt
    | apply mul_small
    | apply bounded_mul
    | apply bounded_add
    | apply const_bound hc
    | exact hx.le
    | exact hy.le
    | exact hu.le

theorem scale_not_larger (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hC : (1+w)*(1-s)/3-m ≠ 0)
    {r H K T : SeqField} {i : WeakKind}
    (hr : 1 < v r) (ht : v r < v T)
    (ha : v (chartA i (c s) (1/r) K) ≤ 1)
    (hb : v (chartB i (c s) (1/r) K) ≤ 1)
    (e : StationaryLevel i (c s) (c w) (c L) (c m) r H K T) : False := by
  have hh := strong_unequal hc hs hr ht.ne' e.1
  have hu : v (r/T) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_iff₀ (zero_lt_one.trans (hr.trans ht))).mpr (by rwa [one_mul])
  have hv := mul_small hh hu
  rw [div_mul_div_cancel₀ (big_ne_zero hr)] at hv
  have h := small_product_sum (s := s) (w := w) (L := L) (m := m) hc hu hv (hr.trans ht) ha hb
  have j := remove_quartic (big_ne_zero hr) e
  rw [eq_neg_of_add_eq_zero_left j,neg_div,mul_div_cancel_right₀ _ (pow_ne_zero _ (big_ne_zero (hr.trans ht))),
    Valuation.map_neg] at h
  have h5 := hc _ (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) hC)
  simp only [map_mul,map_add,map_sub,map_div₀,map_one,map_ofNat] at h5
  exact h.ne h5

theorem bounded_cross_strong (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) {r H K T : SeqField} {i : WeakKind}
    (hr : 1 < v r) (ht : v (T/r) ≤ 1)
    (hb : v (chartB i (c s) (1/r) K) ≤ 1)
    (e : StationaryLevel i (c s) (c w) (c L) (c m) r H K T) :
    v (H/r) < 1 := by
  let y := H/r
  let x := r⁻¹
  let t := T/r
  let q := 1-s
  let C := (1+w)*q/3-m
  let b := chartB i (c s) (1/r) K
  let a := q^2/12
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs.symm)) (by norm_num)
  let z := c (2*C)*t-c (2*q/3)-(c (q*(1+s)/2)+c w*b)*x
  have hx : v x < 1 := inverse_small hr
  have hz : v z ≤ 1 := bounded_sub (bounded_sub (bounded_mul (const_bound hc _) ht)
    (const_bound hc _)) (bounded_mul (bounded_add (const_bound hc _)
      (bounded_mul (const_bound hc _) hb)) hx.le)
  have he : c a*y^4 = (z+c q*y)*x := by
    have h := e.2.2.2
    rw [strong_B_expansion] at h
    have hi := mul_inv_cancel₀ (big_ne_zero hr)
    simp only [z,t,b,C,a,q,y,x,map_add,map_sub,map_mul,map_one,map_ofNat,map_div₀,
      map_inv₀,map_pow,div_eq_mul_inv,inv_pow] at h ⊢
    linear_combination (r⁻¹)^2 * h - 2*(1-c s)/3*r⁻¹ * hi
  by_contra! hy
  change 1 ≤ v y at hy
  have hu : v (z+c q*y) ≤ v y := V.valuation.map_add_le (hz.trans hy)
    (by rw [map_mul]; exact mul_le_of_le_one_left (val_nonneg _ _) (const_bound hc _))
  have hu' : v ((z+c q*y)*x) < v y := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hu (val_nonneg _ _)).trans_lt
      (mul_lt_of_lt_one_right (zero_lt_one.trans_le hy) hx)
  rw [← he,map_mul,hc a ha,one_mul,map_pow] at hu'
  exact (not_lt_of_ge (le_self_pow₀ hy (by decide : (4:ℕ) ≠ 0))) hu'

theorem weak_bounded_excluded (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hC : (1+w)*(1-s)/3-m ≠ 0)
    (hne : (1+w)*(1-s)/3-m ≠ (1-s)/3)
    {r H K T : SeqField} {i : WeakKind} (hr : 1 < v r)
    (ha : v (chartA i (c s) (1/r) K) ≤ 1)
    (hb : v (chartB i (c s) (1/r) K) ≤ 1)
    (e : StationaryLevel i (c s) (c w) (c L) (c m) r H K T) : False := by
  rcases lt_or_ge (v r) (v T) with h | h
  · exact scale_not_larger hc hs hC hr h ha hb e
  have ht : v (T/r) ≤ 1 := by
    rw [Valuation.map_div,div_le_iff₀ (zero_lt_one.trans hr),one_mul]
    exact h
  have hy := bounded_cross_strong hc hs hr ht hb e
  have hx := inverse_small hr
  apply exclude_small hc hs hs0 hne hr ht hy _ _ e
  · rw [div_eq_mul_inv _ (r^2),← inv_pow,pow_two]
    exact mul_small ha (small_mul hx hx.le)
  · intro _
    rw [div_eq_mul_inv _ r]
    exact mul_small hb hx

theorem common_weak_bias (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hw : w ≠ 0)
    {r H K T : SeqField} (hr : 1 < v r) (ht : v T ≤ 1)
    (hy : v (H/r) ≤ 1)
    (e : StationaryLevel .common (c s) (c w) (c L) (c m) r H K T) :
    v K ≤ 1 := by
  let q := 1-s
  let C := (1+w)*q/3-m
  let f := q*(1+s)/2
  let a := q^2/12
  let x := r⁻¹
  let y := H/r
  have hx := (inverse_small hr).le
  have hy' : v y ≤ 1 := hy
  have hx' : v x ≤ 1 := hx
  let z := c (2*C)*T*x*x - (c (2*q/3)*x - c q*y*x+c f*x*x+c a*y^4) -
    c w*(c (2*q/3)*x+c f)*x*x
  have hz : v z ≤ 1 := by
    unfold z
    repeat' first
      | assumption
      | apply bounded_sub
      | apply bounded_add
      | apply bounded_mul
      | apply bounded_pow
      | apply const_bound hc
  have eq : c (w*a)*K^4 = z + c (w*q)*x*x*K := by
    have u := e.2.2.2
    rw [strong_B_expansion,strong_B_expansion,one_div] at u
    have hi := mul_inv_cancel₀ (big_ne_zero hr)
    simp only [a,z,y,x,C,f,q,map_sub,map_pow,map_mul,map_add,map_ofNat,map_one,
      map_inv₀,map_div₀,div_eq_mul_inv,inv_pow,inv_inv] at u ⊢
    linear_combination (r⁻¹)^2 * u -
      (2*(1-c s)/3*r⁻¹+c w*((1-c s)^2/12)*K^4*(r*r⁻¹+1))*hi
  apply le_of_not_gt
  intro hk
  have hu := V.valuation.map_add_le (hz.trans hk.le)
    (show v (c (w*q)*x*x*K) ≤ v K by
      rw [map_mul]
      exact mul_le_of_le_one_left (val_nonneg V _)
        (bounded_mul (bounded_mul (const_bound hc _) hx) hx))
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs.symm)) (by norm_num)
  rw [← eq,map_mul,hc _ (mul_ne_zero hw ha),one_mul,map_pow] at hu
  exact (not_le.mpr (lt_self_pow₀ hk (by decide : 1 < (4:ℕ)))) hu

theorem common_weak_A (hc : TrivialOnConstants V) {s : ℂ} {r K : SeqField}
    (hr : 1 < v r) (hk : v K ≤ 1) : v (chartA .common (c s) (1/r) K/r^2) < 1 := by
  let q := 1-s
  let x := r⁻¹
  have hx : v x < 1 := inverse_small hr
  let b := c (q/3)*x^2 - c q*x*K+c (q*(1+s)/2)*x - c (s*q/3)*K^3+
    K^2-c (1+s)*K+c ((2*s+1)/3)
  have hb : v b ≤ 1 := by
    unfold b
    repeat' first
      | assumption
      | exact hx.le
      | apply bounded_sub
      | apply bounded_add
      | apply bounded_mul
      | apply bounded_pow
      | apply const_bound hc
  have he : chartA .common (c s) (1/r) K/r^2 =
      (b*x-c (q^2/12)*K^4)*x := by
    rw [strong_A_expansion,one_div]
    have hi := mul_inv_cancel₀ (big_ne_zero hr)
    simp only [b,x,q,map_sub,map_add,map_mul,map_ofNat,map_one,map_div₀,map_pow,
      div_eq_mul_inv,map_inv₀,inv_pow,inv_inv]
    linear_combination -((1-c s)^2/12*K^4*r⁻¹)*hi
  rw [he]
  exact mul_small (bounded_sub (bounded_mul hb hx.le)
    (bounded_mul (const_bound hc _) (bounded_pow hk 4))) hx

theorem small_scale_strong (hc : TrivialOnConstants V) {s : ℂ}
    (hs : s ≠ 1) (hs0 : s ≠ 0)
    {r H T : SeqField} (hr : 1 < v r) (ht : v T ≤ 1)
    (hy : v (H/r) ≤ 1) (ha : v (chartA .common (c s) r H/r^2) ≤ 1)
    (e : chartE .common (c s) r H T = 0) : v (H/r) < 1 := by
  let q := 1-s
  let x := r⁻¹
  let y := H/r
  have hx : v x < 1 := inverse_small hr
  have hy' : v y ≤ 1 := hy
  let b := c (q/3) - c q*y + c (q*(1+s)/2)*x + y^2 -
    c (1+s)*y*x + c ((2*s+1)/3)*x*x
  have hb : v b ≤ 1 := by
    unfold b
    repeat' first | assumption | exact hx.le | apply bounded_sub | apply bounded_add |
      apply bounded_mul | apply bounded_pow | apply const_bound hc
  let z := c (q^2/3)*T*y^3 + c q*(1-T*x) + c (1+s)*x - c 2*y
  have hz : v z ≤ 1 := by
    unfold z
    have h1 : v (1:SeqField) ≤ 1 := by simp
    repeat' first | assumption | exact hx.le | apply bounded_sub | apply bounded_add |
      apply bounded_mul | apply bounded_pow | apply const_bound hc
  have hA : c (s*q/3)*y^3+c (q^2/12)*y^4 = (b-chartA .common (c s) r H/r^2)*x := by
    rw [strong_A_expansion]
    have hi := mul_inv_cancel₀ (big_ne_zero hr)
    simp only [b,y,x,q,map_add,map_sub,map_mul,map_one,map_ofNat,map_div₀,map_pow,
      div_eq_mul_inv,map_inv₀,inv_pow]
    linear_combination ((1-c s)/3*(r*r⁻¹+1)-(1-c s)*H*r⁻¹+
      (1-c s)*(1+c s)/2*r⁻¹)*r⁻¹ * hi
  have hE : c (s*q)*y^3+c (q^2/3)*y^4 = -(z*x*y) := by
    have h := strong_rescale (big_ne_zero hr) e
    simp only [z,y,x,q,map_add,map_sub,map_mul,map_one,map_ofNat,map_div₀,map_pow,
      div_eq_mul_inv,map_inv₀,inv_pow] at h ⊢
    linear_combination (H*r⁻¹)*h
  have hsmall := V.valuation.map_add_lt
    (mul_small (const_bound hc 12) (mul_small (bounded_sub hb ha) hx))
    (mul_small (const_bound hc 3) (small_mul (mul_small hz hx) hy'))
  rw [← hA,show z*x*y = -(c (s*q)*y^3+c (q^2/3)*y^4) by linear_combination hE] at hsmall
  have hfinal : v (c (s*q)*y^3) < 1 := by
    convert hsmall using 2
    simp only [map_div₀,map_ofNat]
    ring
  rw [map_mul,hc _ (mul_ne_zero hs0 (sub_ne_zero.mpr hs.symm)),one_mul,map_pow] at hfinal
  exact lt_of_not_ge (fun hn => not_lt_of_ge (one_le_pow₀ hn) hfinal)

theorem common_pole_excluded (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hw : w ≠ 0)
    (hC : (1+w)*(1-s)/3-m ≠ 0) (hne : (1+w)*(1-s)/3-m ≠ (1-s)/3)
    {r H K T : SeqField} (hr : 1 < v r)
    (e : StationaryLevel .common (c s) (c w) (c L) (c m) r H K T) : False := by
  have hx : v (1/r) < 1 := by rw [one_div]; exact inverse_small hr
  rcases lt_or_ge 1 (v T) with ht | ht
  · obtain ⟨a,b⟩ := small_signal_common hc hs (one_div_ne_zero (big_ne_zero hr)) hx ht e.2.1
    obtain ⟨u,z⟩ := bound_small_moments (s := s) hc hx.le a b
    exact weak_bounded_excluded hc hs hs0 hC hne hr u z e
  · have hy := strong_unequal hc hs hr (ht.trans_lt hr).ne e.1
    have hk := common_weak_bias hc hs hw hr ht hy e
    have ha := common_weak_A (s := s) hc hr hk
    have htr : v (T/r) ≤ 1 := by
      rw [div_eq_mul_inv]
      exact bounded_mul ht (inverse_small hr).le
    have p := e.2.2.1
    let C := (1+w)*(1-s)/3-m
    have hA : v (chartA .common (c s) r H/r^2) ≤ 1 := by
      have he : chartA .common (c s) r H/r^2 =
          c C*(T/r)^2 - c w*(chartA .common (c s) (1/r) K/r^2)-c (2*L)*(r⁻¹)^2 := by
        simp only [C,map_add,map_sub,map_mul,map_one,map_ofNat,map_div₀,div_eq_mul_inv,
          map_inv₀,inv_pow] at p ⊢
        linear_combination (r⁻¹)^2 * p
      rw [he]
      exact bounded_sub (bounded_sub (bounded_mul (const_bound hc _) (bounded_pow htr 2))
        (bounded_mul (const_bound hc _) ha.le))
        (bounded_mul (const_bound hc _) (bounded_pow (inverse_small hr).le 2))
    exact exclude_small hc hs hs0 hne hr htr
      (small_scale_strong hc hs hs0 hr ht hy hA e.1) ha
      (fun h => False.elim ((not_lt_of_ge ht) h)) e

theorem common_no_pole {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    NoRatioPole p m .common := by
  intro W h r H K T hr e
  have u := (level_bounds hp ((selected_minimum hp).mpr hm)).1
  have ht : (1+p.I)*(1-p.S)/3-m ≠ 0 := by
    unfold qVal at u
    linarith [hp.1.2.1]
  apply common_pole_excluded (V := W) h (s := p.S) (w := p.I) (m := m) (L := p.lam)
    (by exact_mod_cast hp.1.2.1.ne) (by exact_mod_cast hp.1.1.ne')
    (by exact_mod_cast hp.1.2.2.ne') _ _ hr e
  · simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.ofReal_ne_zero.mpr ht
  · have hh : ((qVal p.S/3 : ℝ) : ℂ) ≠ (((1+p.I)*qVal p.S/3-m : ℝ) : ℂ) :=
      Complex.ofReal_injective.ne u.ne
    simpa only [qVal,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using hh.symm

#print axioms strong_A_expansion
#print axioms strong_B_expansion
#print axioms small_ratio_A
#print axioms small_ratio_B
#print axioms small_contradiction
#print axioms exclude_small
#print axioms remainderStrong
#print axioms remove_quartic
#print axioms small_product_sum
#print axioms scale_not_larger
#print axioms bounded_cross_strong
#print axioms weak_bounded_excluded
#print axioms common_weak_bias
#print axioms common_weak_A
#print axioms small_scale_strong
#print axioms common_pole_excluded
#print axioms common_no_pole

end
end MaisO51
