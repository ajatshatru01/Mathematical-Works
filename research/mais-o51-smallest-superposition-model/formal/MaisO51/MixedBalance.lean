import MaisO51.Balance
import MaisO51.Escape

namespace MaisO51
noncomputable section

variable {V : ValuationSubring SeqField}
local notation "v" => V.valuation
local notation "c" => seqConst

theorem mixed_A_expansion {F : Type} [Field F] [CharZero F] {x : F} (hx : x ≠ 0) (s k : F) :
    let q := 1-s
    chartA .mixed s x k = -(q/3)*k^3+(q^2/2*x+1)*k^2 +
      (-(q^2/3)*x^2-q*x+(q-2))*k+q^2/12*x^3-q^2/2*x+q/3*x^2+q*x+(1-2*q/3) := by
  dsimp [chartA,commonA,affineA,offset,rowVariance]
  have hi := mul_inv_cancel₀ hx
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  linear_combination ((1-s)^2/12*(-4*k^3+6*k^2*x-4*k*x^2+x^3))*hi

def mixB0 (q x : SeqField) := q^2/4*x^2 - q^2/2 + 2*q/3*x + q

def mixB1 (q x : SeqField) := -(2*q^2/3)*x - q

def mixA0 (q x : SeqField) := q^2/12*x^3-q^2/2*x+q/3*x^2+q*x+(1-2*q/3)

def mixA1 (q x : SeqField) := -(q^2/3)*x^2-q*x+(q-2)

def mixA2 (q x : SeqField) := q^2/2*x+1

theorem mixed_coefficients (hc : TrivialOnConstants V) (q : ℂ) {x : SeqField} (hx : v x ≤ 1) :
    v (mixB0 (c q) x) ≤ 1 ∧ v (mixB1 (c q) x) ≤ 1 ∧
    v (mixA0 (c q) x) ≤ 1 ∧ v (mixA1 (c q) x) ≤ 1 ∧ v (mixA2 (c q) x) ≤ 1 := by
  have h0 := const_bound hc q
  have h1 := const_bound hc (1:ℂ)
  have h2 := const_bound hc (2:ℂ)
  have h3 := const_bound hc ((3:ℂ)⁻¹)
  have h4 := const_bound hc ((4:ℂ)⁻¹)
  have h5 := const_bound hc ((2:ℂ)⁻¹)
  have h6 := const_bound hc ((12:ℂ)⁻¹)
  simp only [map_one,map_ofNat,map_inv₀] at h1 h2 h3 h4 h5 h6
  simp only [mixB0,mixB1,mixA0,mixA1,mixA2,div_eq_mul_inv]
  repeat' first
    | assumption
    | apply And.intro
    | apply bounded_add
    | apply bounded_sub
    | apply bounded_pow
    | apply bounded_mul
    | rw [Valuation.map_neg]

theorem mixed_exact {s : ℂ} {x : SeqField} (hx : x ≠ 0) (k : SeqField) :
    let q := 1-s
    chartA .mixed (c s) x k = c (-(q/3))*k^3 + mixA2 (c q) x*k^2 +
      mixA1 (c q) x*k + mixA0 (c q) x ∧
    chartB .mixed (c s) x k = c (q^2/2)*k^2 + mixB1 (c q) x*k + mixB0 (c q) x := by
  dsimp only
  rw [mixed_A_expansion hx,mixed_B_identity hx]
  simp only [mixA0,mixA1,mixA2,mixB0,mixB1,map_add,map_sub,map_mul,map_neg,map_ofNat,
    map_one,map_div₀,map_pow]
  constructor <;> ring

theorem mixed_bounded (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hC : (1+w)*(1-s)/3-m ≠ 0)
    (hne : (1+w)*(1-s)/3-m ≠ (1-s)/3)
    {r H K T : SeqField} (hr : 1 < v r) (hk : v K ≤ 1)
    (e : StationaryLevel .mixed (c s) (c w) (c L) (c m) r H K T) : False := by
  have hx : v (1/r) ≤ 1 := by rw [one_div]; exact (inverse_small hr).le
  obtain ⟨a,b,d,f,g⟩ := mixed_coefficients hc (1-s) hx
  obtain ⟨p,q⟩ := mixed_exact (s := s) (one_div_ne_zero (big_ne_zero hr)) K
  apply weak_bounded_excluded hc hs hs0 hC hne hr _ _ e
  · rw [p]
    repeat' first | assumption | apply bounded_add | apply bounded_mul | apply bounded_pow | apply const_bound hc
  · rw [q]
    repeat' first | assumption | apply bounded_add | apply bounded_mul | apply bounded_pow | apply const_bound hc

theorem mixed_cross_normal {s w L m : ℂ} {r H K T : SeqField}
    (hr : r ≠ 0) (e : StationaryLevel .mixed (c s) (c w) (c L) (c m) r H K T) :
    let q := 1-s
    let C := (1+w)*q/3-m
    let x := 1/r
    let y := H/r
    let z := K/r
    let t := T/r
    c (q^2/12)*y^4+c (w*(q^2/2))*z^2 =
      (c (2*C)*t-c (2*q/3)+c q*y-c (q*(1+s)/2)*x-
      c w*(mixB1 (c q) x*z+mixB0 (c q) x*x))*x := by
  have h := e.2.2.2
  rw [strong_B_expansion,(mixed_exact (s := s) (one_div_ne_zero hr) K).2] at h
  have hi := mul_inv_cancel₀ hr
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,map_pow,map_div₀,
    map_inv₀,div_eq_mul_inv,inv_pow] at h ⊢
  linear_combination (r⁻¹)^2*h - 2*(1-c s)/3*r⁻¹*hi

theorem cross_dominance (hc : TrivialOnConstants V)
    {a b d f g j w : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {x y z t u l : SeqField} (hx : v x < 1) (hu : v u ≤ 1) (hl : v l ≤ 1)
    (hz : v z = v t) (hy : 1 < v z → v y ≤ 1)
    (e : c a*y^4+c b*z^2 = (c d*t-c f+c g*y-c j*x-c w*(l*z+u*x))*x) :
    v z ≤ 1 ∧ v y ≤ 1 := by
  have hbound (M : V.ValueGroup) (hm : 1 ≤ M) (h₁ : v y ≤ M) (h₂ : v z ≤ M) :
      v (c a*y^4+c b*z^2) < M := by
    have step {A B : SeqField} (hA : v A ≤ 1) (hB : v B ≤ M) : v (A*B) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left (val_nonneg _ _) hA).trans hB
    rw [e,map_mul]
    apply lt_of_le_of_lt _ (mul_lt_of_lt_one_right (zero_lt_one.trans_le hm) hx)
    apply mul_le_mul_of_nonneg_right _ (val_nonneg _ _)
    exact V.valuation.map_sub_le (V.valuation.map_sub_le
      (V.valuation.map_add_le (V.valuation.map_sub_le (step (const_bound hc _) (hz.symm.le.trans h₂))
        ((const_bound hc _).trans hm)) (step (const_bound hc _) h₁))
      ((bounded_mul (const_bound hc _) hx.le).trans hm))
      (step (const_bound hc _) (V.valuation.map_add_le (step hl h₂) ((bounded_mul hu hx.le).trans hm)))
  have a₁ : v (c a*y^4) = v y^4 := by rw [map_mul,hc _ ha,one_mul,map_pow]
  have b₁ : v (c b*z^2) = v z^2 := by rw [map_mul,hc _ hb,one_mul,map_pow]
  have hh : v z ≤ 1 := by
    apply le_of_not_gt
    intro h
    have he := hbound (v z) h.le ((hy h).trans h.le) le_rfl
    have hz' := lt_self_pow₀ h (by decide : 1 < (2:ℕ))
    have ht' := (bounded_mul (const_bound hc a) (bounded_pow (hy h) 4)).trans_lt h
    rw [Valuation.map_add_eq_of_lt_right _ (ht'.trans (hz'.trans_eq b₁.symm)),b₁] at he
    exact (not_lt_of_ge hz'.le) he
  refine ⟨hh,le_of_not_gt fun h => ?_⟩
  have he := hbound (v y) h.le le_rfl (hh.trans h.le)
  have hy' := lt_self_pow₀ h (by decide : 1 < (4:ℕ))
  have ht' := (bounded_mul (const_bound hc b) (bounded_pow hh 2)).trans_lt h
  rw [Valuation.map_add_eq_of_lt_left _ (ht'.trans (hy'.trans_eq a₁.symm)),a₁] at he
  exact (not_lt_of_ge hy'.le) he

theorem mixed_slower (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hw : w ≠ 0)
    {r H K T : SeqField} (hr : 1 < v r)
    (ht : v (T/r) < 1) (hy : v (H/r) < 1) (hz : v (K/r) < 1)
    (e : StationaryLevel .mixed (c s) (c w) (c L) (c m) r H K T) : False := by
  let q := 1-s
  let C := (1+w)*q/3-m
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  have hx : v (1/r) < 1 := by rw [one_div]; exact inverse_small hr
  obtain ⟨a,b,d,f,g⟩ := mixed_coefficients hc q hx.le
  obtain ⟨p,u⟩ := mixed_exact (s := s) (one_div_ne_zero (big_ne_zero hr)) K
  have hj := strong_square hc hs hs0 hr ht.le hy e.1
  have hB := small_ratio_B (s := s) hc hr hy hj
  have hh : v (chartB .common (c s) r H/r) ≤ 1 := by
    have h := bounded_add hB.le (const_bound hc (2*((1-s)/3)))
    rwa [sub_add_cancel] at h
  have he : c (w*(q^2/2))*(K^2/r) =
      c (2*C)*(T/r)-chartB .common (c s) r H/r-
      c w*(mixB1 (c q) (1/r)*(K/r)+mixB0 (c q) (1/r)*(1/r)) := by
    have j := e.2.2.2
    rw [u] at j
    simp only [q,C,map_sub,map_add,map_pow,map_mul,map_div₀,map_ofNat,map_one,
      map_inv₀,div_eq_mul_inv] at j ⊢
    linear_combination r⁻¹ * j
  have hk : v (K^2/r) ≤ 1 := by
    have h := bounded_sub (bounded_sub (bounded_mul (const_bound hc (2*C)) ht.le) hh)
      (bounded_mul (const_bound hc w) (bounded_add (bounded_mul b hz.le) (bounded_mul a hx.le)))
    rw [← he,map_mul,hc _ (mul_ne_zero hw (div_ne_zero (pow_ne_zero _ hq) (by norm_num))),one_mul] at h
    exact h
  have ha : v (chartA .mixed (c s) (1/r) K/r^2) < 1 := by
    rw [p,show (c (-(q/3))*K^3+mixA2 (c q) (1/r)*K^2+mixA1 (c q) (1/r)*K+
        mixA0 (c q) (1/r))/r^2 =
        c (-(q/3))*(K^2/r)*(K/r)+mixA2 (c q) (1/r)*(K/r)*(K/r)+
        mixA1 (c q) (1/r)*(K/r)*(1/r)+mixA0 (c q) (1/r)*(1/r)*(1/r) by
          simp only [div_eq_mul_inv,inv_pow]; ring]
    exact V.valuation.map_add_lt (V.valuation.map_add_lt (V.valuation.map_add_lt
      (mul_small (bounded_mul (const_bound hc _) hk) hz) (mul_small (bounded_mul g hz.le) hz))
      (mul_small (bounded_mul f hz.le) hx)) (mul_small (bounded_mul d hx.le) hx)
  have hA := small_ratio_A (s := s) hc hr hy hj
  have hp := V.valuation.map_add_lt (V.valuation.map_add_lt hA (mul_small (const_bound hc w) ha))
    (mul_small (const_bound hc (2*L)) (small_mul hx hx.le))
  have eq : chartA .common (c s) r H/r^2-c (q/3)+c w*(chartA .mixed (c s) (1/r) K/r^2)+
      c (2*L)*(1/r*(1/r)) = c C*(T/r)^2-c (q/3) := by
    have j := e.2.2.1
    simp only [C,q,map_sub,map_add,map_pow,map_mul,map_div₀,map_ofNat,map_one,
      map_inv₀,div_eq_mul_inv,inv_pow] at j ⊢
    linear_combination (r⁻¹)^2*j
  rw [eq,Valuation.map_sub_swap] at hp
  have hu := V.valuation.map_add_lt hp
    (show v (c C*(T/r)^2) < 1 by rw [pow_two]; exact mul_small (const_bound hc _) (small_mul ht ht.le))
  rw [sub_add_cancel,hc _ (div_ne_zero hq (by norm_num))] at hu
  exact lt_irrefl _ hu

def TopMixed (W : ValuationSubring SeqField) (s w : ℂ) (y z t : SeqField) : Prop :=
  let q := 1-s
  W.valuation (c (s*q)*y^2+c (q^2/3)*(1+t)*y^3) < 1 ∧
  W.valuation (c q*z^2+c (q^2)*t*z) < 1 ∧
  W.valuation (c (s*q/3)*y^3+c (q^2/12)*y^4+c (w*q/3)*z^3) < 1 ∧
  W.valuation (c (q^2/12)*y^4+c (w*(q^2/2))*z^2) < 1

set_option maxHeartbeats 1600000 in
theorem top_mixed (hc : TrivialOnConstants V) {s w L m : ℂ}
    {r H K T : SeqField} (hr : 1 < v r)
    (ht : v (T/r) ≤ 1) (hy : v (H/r) ≤ 1) (hz : v (K/r) ≤ 1)
    (e : StationaryLevel .mixed (c s) (c w) (c L) (c m) r H K T) :
    TopMixed V s w (H/r) (K/r) (T/r) := by
  let q := 1-s
  let C := (1+w)*q/3-m
  let x := 1/r
  let y := H/r
  let z := K/r
  let t := T/r
  have hx : v x < 1 := by unfold x; rw [one_div]; exact inverse_small hr
  have hx' := hx.le
  have hy' : v y ≤ 1 := hy
  have hz' : v z ≤ 1 := hz
  have ht' : v t ≤ 1 := ht
  have h1 : v (1:SeqField) ≤ 1 := by simp
  obtain ⟨a,b,d,f,g⟩ := mixed_coefficients hc q hx.le
  have hn := big_ne_zero hr
  refine ⟨?_,?_,?_,?_⟩
  · have j := strong_rescale hn e.1
    have hh : c (s*q)*y^2 + c (q^2/3)*(1+t)*y^3 =
        (c 2*y+c q*(t-1)-c (1+s)*x)*x := by
      simp only [x,y,t,q,map_sub,map_add,map_pow,map_mul,map_div₀,map_ofNat,map_one,
        map_inv₀,div_eq_mul_inv] at j ⊢
      linear_combination j
    rw [hh]
    apply mul_small _ hx
    repeat' first | assumption | apply bounded_add | apply bounded_sub | apply bounded_mul | apply const_bound hc
  · have j := e.2.1
    have hh : c q*z^2 + c (q^2)*t*z =
        ((c (q^2)*x+c 2)*z + (c (2*q^2/3)*x+c q)*t -
          (c (q^2/3)*x^2+c q*x+c (2-q))*x)*x := by
      simp only [chartE,x,z,t,q,map_sub,map_add,map_pow,map_mul,map_div₀,map_ofNat,map_one,
        map_inv₀,div_eq_mul_inv] at j ⊢
      linear_combination (r⁻¹)^2*j
    rw [hh]
    apply mul_small _ hx
    repeat' first | assumption | apply bounded_add | apply bounded_sub | apply bounded_mul |
      apply bounded_pow | apply const_bound hc
  · have j := e.2.2.1
    rw [strong_A_expansion,(mixed_exact (s := s) (one_div_ne_zero hn) K).1] at j
    have hh : c (s*q/3)*y^3 + c (q^2/12)*y^4 + c (w*q/3)*z^3 =
        (c (q/3)-c q*y+c (q*(1+s)/2)*x+y^2-c (1+s)*y*x+c ((2*s+1)/3)*x*x+
         c w*(mixA2 (c q) x*z^2+mixA1 (c q) x*z*x+mixA0 (c q) x*x*x)+
         c (2*L)*x*x-c C*t^2)*x := by
      have hi := mul_inv_cancel₀ hn
      simp only [x,y,z,t,q,C,map_sub,map_add,map_pow,map_mul,map_div₀,map_ofNat,map_one,
        map_neg,map_inv₀,div_eq_mul_inv,inv_pow] at j ⊢
      linear_combination -(r⁻¹)^3*j +
        ((1-c s)/3*(r*r⁻¹+1)-(1-c s)*H*r⁻¹+(1-c s)*(1+c s)/2*r⁻¹)*r⁻¹*hi
    rw [hh]
    apply mul_small _ hx
    repeat' first | assumption | apply bounded_add | apply bounded_sub | apply bounded_mul |
      apply bounded_pow | apply const_bound hc
  · rw [mixed_cross_normal hn e]
    apply mul_small _ hx
    repeat' first | assumption | apply bounded_add | apply bounded_sub | apply bounded_mul |
      apply bounded_pow | apply const_bound hc

theorem tiny_factor {a b : SeqField} (ha : v a = 1) (h : v (a*b) < 1) : v b < 1 := by
  rwa [map_mul,ha,one_mul] at h

theorem fourth_close {a b : SeqField} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (h : v (a-b) < 1) : v (a^4-b^4) < 1 := by
  rw [show a^4-b^4 = (a-b)*((a+b)*(a^2+b^2)) by ring]
  exact small_mul h (bounded_mul (bounded_add ha hb)
    (bounded_add (bounded_pow ha _) (bounded_pow hb _)))

set_option maxHeartbeats 1600000 in
theorem mixed_unit_exclusion (hc : TrivialOnConstants V) {s w : ℂ} (hs : s ≠ 1)
    (hp : (6*s/(s-1))^4 + 6*(1/2-s/2)^2*w ≠ 0)
    {y z t : SeqField} (hy : v y = 1) (hz : v z = 1) (ht : v t ≤ 1)
    (h : TopMixed V s w y z t) : False := by
  let q := 1-s
  let a := q^2/12
  let b := w*(q^2/2)
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero _ hq) (by norm_num)
  obtain ⟨E,F,P,Q⟩ := h
  have he := V.valuation.map_sub_lt (V.valuation.map_add_lt
    (V.valuation.map_add_lt (mul_small (const_bound hc (-3)) P)
      (mul_small hy.le E)) (mul_small (bounded_mul (const_bound hc w) hz.le) F))
    (mul_small (bounded_mul (const_bound hc 2) ht) Q)
  have hu : v (1+2*t) < 1 := by
    apply tiny_factor (a := c a*y^4) (by rw [map_mul,hc _ ha,map_pow,hy,one_pow,one_mul])
    convert he using 2
    simp only [a,q,map_mul,map_pow,map_one,map_neg,map_div₀,map_sub,map_ofNat]
    ring
  have hE := V.valuation.map_sub_lt (mul_small (const_bound hc 6) E)
    (mul_small (bounded_mul (const_bound hc (q^2)) (bounded_pow hy.le 3)) hu)
  have hY : v (y - c (6*s/(s-1))) < 1 := by
    apply tiny_factor (a := c (q^2)*y^2)
      (by rw [map_mul,hc _ (pow_ne_zero _ hq),map_pow,hy,one_pow,one_mul])
    have hi : c (q^2)*c (6*s/(s-1)) = -(6*c (s*q)) := by
      rw [← map_mul,show q^2*(6*s/(s-1)) = -(6*(s*q)) by
        rw [show s-1 = -q by unfold q; ring,← mul_div_assoc]; apply (div_eq_iff (neg_ne_zero.mpr hq)).mpr; ring,map_neg,map_mul,map_ofNat]
    rw [mul_comm _ (y^2),mul_assoc,mul_sub,hi]
    convert hE using 2
    simp only [map_mul,map_pow,map_one,map_neg,map_div₀,map_sub,map_ofNat,q]
    ring
  have hF := V.valuation.map_sub_lt (mul_small (const_bound hc 2) F)
    (mul_small (bounded_mul (const_bound hc (q^2)) hz.le) hu)
  have hZ : v (z - c (1/2-s/2)) < 1 := by
    apply tiny_factor (a := c (2*q)*z)
      (by rw [map_mul,hc _ (mul_ne_zero (by norm_num) hq),hz,one_mul])
    convert hF using 2
    simp only [q,map_mul,map_pow,map_one,map_neg,map_div₀,map_sub,map_ofNat]
    ring
  have eq := fourth_close hy.le (const_bound hc _) hY
  have ek := small_mul hZ (bounded_add hz.le (const_bound hc (1/2-s/2)))
  have hl := V.valuation.map_sub_lt Q (V.valuation.map_add_lt (mul_small (const_bound hc a) eq)
    (mul_small (const_bound hc b) ek))
  have hfinal : v (c (a*((6*s/(s-1))^4+6*(1/2-s/2)^2*w))) < 1 := by
    convert hl using 2
    simp only [a,b,q,map_mul,map_pow,map_add,map_one,map_div₀,map_sub,map_ofNat]
    ring
  exact hfinal.ne (hc _ (mul_ne_zero ha hp))

set_option maxHeartbeats 800000 in
theorem mixed_pole_excluded (hc : TrivialOnConstants V) {s w L m : ℂ}
    (hs : s ≠ 1) (hs0 : s ≠ 0) (hw : w ≠ 0)
    (hC : (1+w)*(1-s)/3-m ≠ 0) (hne : (1+w)*(1-s)/3-m ≠ (1-s)/3)
    (hp : (6*s/(s-1))^4 + 6*(1/2-s/2)^2*w ≠ 0)
    {r H K T : SeqField} (hr : 1 < v r)
    (e : StationaryLevel .mixed (c s) (c w) (c L) (c m) r H K T) : False := by
  have hx : v (1/r) ≤ 1 := by rw [one_div]; exact (inverse_small hr).le
  by_cases hk : v K ≤ 1
  · exact mixed_bounded hc hs hs0 hC hne hr hk e
  have ht : 1 < v T := lt_of_not_ge fun h => hk (weak_mixed_bound hc hs hx h e.2.1)
  have hkt := (small_signal_mixed hc hs hx ht e.2.1).resolve_left hk
  have hz : v (K/r) = v (T/r) := by rw [Valuation.map_div,Valuation.map_div,hkt]
  have hy : 1 < v (K/r) → v (H/r) ≤ 1 := by
    intro h
    apply strong_unequal hc hs hr _ e.1
    rw [hz,Valuation.map_div] at h
    exact ne_of_gt (by simpa using (lt_div_iff₀ (zero_lt_one.trans hr)).mp h)
  let q := 1-s
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  have ha : q^2/12 ≠ 0 := div_ne_zero (pow_ne_zero _ hq) (by norm_num)
  have hb : w*(q^2/2) ≠ 0 := mul_ne_zero hw (div_ne_zero (pow_ne_zero _ hq) (by norm_num))
  obtain ⟨u,l,_⟩ := mixed_coefficients hc q hx
  have hx' : v (1/r) < 1 := by rw [one_div]; exact inverse_small hr
  obtain ⟨h₁,h₂⟩ := cross_dominance hc ha hb hx' u l hz hy (mixed_cross_normal (big_ne_zero hr) e)
  have h₃ := hz.symm.le.trans h₁
  have hf := top_mixed hc hr h₃ h₂ h₁ e
  have hQ := hf.2.2.2
  have hu : v (c (q^2/12)*(H/r)^4) = v (H/r)^4 := by rw [map_mul,hc _ ha,one_mul,map_pow]
  have hv : v (c (w*(q^2/2))*(K/r)^2) = v (K/r)^2 := by rw [map_mul,hc _ hb,one_mul,map_pow]
  rcases h₁.eq_or_lt with h₁' | h₁'
  · have hj : v (H/r) = 1 := by
      apply h₂.eq_of_not_lt
      intro h
      have hh := V.valuation.map_sub_lt hQ
        (show v (c (q^2/12)*(H/r)^4) < 1 by rw [hu]; exact pow_lt_one₀ (val_nonneg _ _) h (by decide))
      rw [add_sub_cancel_left,hv,h₁',one_pow] at hh
      exact lt_irrefl _ hh
    exact mixed_unit_exclusion hc hs hp hj h₁' h₃ hf
  · have hj := V.valuation.map_sub_lt hQ
      (show v (c (w*(q^2/2))*(K/r)^2) < 1 by rw [hv]; exact pow_lt_one₀ (val_nonneg _ _) h₁' (by decide))
    rw [add_sub_cancel_right,hu] at hj
    have h : v (H/r) < 1 := lt_of_not_ge fun h => not_lt_of_ge (one_le_pow₀ h) hj
    exact mixed_slower hc hs hs0 hw hr (hz.symm.trans_lt h₁') h h₁' e

theorem mixed_no_pole {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    NoRatioPole p m .mixed := by
  intro W h r H K T hr e
  have u := (level_bounds hp ((selected_minimum hp).mpr hm)).1
  have ht : (1+p.I)*(1-p.S)/3-m ≠ 0 := by
    unfold qVal at u
    linarith [hp.1.2.1]
  apply mixed_pole_excluded (V := W) h (s := p.S) (w := p.I) (m := m) (L := p.lam)
    (by exact_mod_cast hp.1.2.1.ne) (by exact_mod_cast hp.1.1.ne')
    (by exact_mod_cast hp.1.2.2.ne') _ _ (mixed_positive p.S p.I hp.1.1 hp.1.2.1 hp.1.2.2) hr e
  · simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.ofReal_ne_zero.mpr ht
  · have hh : ((qVal p.S/3 : ℝ) : ℂ) ≠ (((1+p.I)*qVal p.S/3-m : ℝ) : ℂ) :=
      Complex.ofReal_injective.ne u.ne
    simpa only [qVal,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using hh.symm

theorem all_level_projections (p : Parameters) (hp : Admissible p) (m : ℝ)
    (hm : MinimumAt p m) (i : WeakKind) : FiniteProjections p m i := by
  cases i with
  | affine => exact finite_affine hp hm
  | common => exact projections_of_no_pole hp hm (common_no_pole hp hm)
  | mixed => exact projections_of_no_pole hp hm (mixed_no_pole hp hm)

theorem winning_finiteness {p : Parameters} (hp : Admissible p) :
    (representatives p).Finite ∧ (winners p).Finite :=
  finite_from_projections all_level_projections hp

theorem selected_roots_finite {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : Selected p m) : (rootSet p m).Finite :=
  (root_finite_iff hp hm).mpr (winning_finiteness hp).1

theorem complex_isolation {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) {i : WeakKind} {Z : Set LevelPoint}
    (he : ∀ z : LevelPoint, z.1 ≠ 0 → (z ∈ Z ↔ z ∈ levelLocus p m i))
    {z : LevelPoint} (hz : z ∈ levelLocus p m i) :
    ∃ U : Set LevelPoint, IsOpen U ∧ z ∈ U ∧ U ∩ Z = {z} := by
  refine isolated_over_ratio Z Prod.fst continuous_fst z ((he z hz.1).mpr hz) hz.1 ?_ ?_
  · apply (all_level_projections p hp m hm i).1.subset
    rintro r ⟨⟨y,hy,rfl⟩,hn⟩
    exact ⟨y,(he y hn).mp hy,rfl⟩
  · apply (finite_fixed_ratio hp hm i z.1 hz.1).subset
    rintro y ⟨hy,hr⟩
    exact ⟨(he y (hr.symm ▸ hz.1)).mp hy,hr⟩

theorem all_level_isolated {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) {i : WeakKind} {z : LevelPoint} (hz : z ∈ levelLocus p m i) :
    ∃ U : Set LevelPoint, IsOpen U ∧ z ∈ U ∧ U ∩ levelLocus p m i = {z} :=
  complex_isolation hp hm (fun _ _ => Iff.rfl) hz

theorem physical_count {p : Parameters} (hp : Admissible p) :
    (winners p).ncard = 2 * ((representatives p).ncard + AxisCount p) :=
  winner_count hp (winning_finiteness hp).1

theorem full_level_finite {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) (i : WeakKind) : (levelLocus p m i).Finite := by
  have f := (all_level_projections p hp m hm i).1
  have g (r : ℂ) (hr : r ∈ Prod.fst '' levelLocus p m i) :
      {z ∈ levelLocus p m i | z.1 = r}.Finite := by
    obtain ⟨z,hz,rfl⟩ := hr
    exact finite_fixed_ratio hp hm i _ hz.1
  apply (f.biUnion g).subset
  intro z hz
  simp only [Set.mem_iUnion]
  exact ⟨z.1,⟨z,hz,rfl⟩,hz,rfl⟩

abbrev AffinePoint := ℂ × ℂ × ℂ

def affineLocus (p : Parameters) (m : ℝ) : Set AffinePoint :=
  {z | let a := z.1
       let T := z.2.1
       let H := z.2.2
       let s := (p.S : ℂ)
       let d := (p.I : ℂ)*rowVariance (1-s)
       let C := (1-s)/3+d-m
       a ≠ 0 ∧ chartE .common s a⁻¹ H T = 0 ∧
       chartA .common s a⁻¹ H + d*(a^2+1) + 2*p.lam - C*T^2 = 0 ∧
       chartB .common s a⁻¹ H + 2*d*a - 2*C*T = 0}

def dropAffine (z : LevelPoint) : AffinePoint := (z.1⁻¹,z.2.1,z.2.2.1)

theorem affine_image (p : Parameters) (m : ℝ) :
    affineLocus p m = dropAffine '' levelLocus p m .affine := by
  ext z
  constructor
  · rintro ⟨hn,hc,hp,hq⟩
    let s := (p.S : ℂ)
    let a := z.1
    let T := z.2.1
    let K := 1-(1-s)*(T+1-a)/2
    refine ⟨(a⁻¹,T,z.2.2,K),⟨inv_ne_zero hn,hc,?_,?_,?_⟩,?_⟩
    · simp only [chartE,one_div,inv_inv,K,s,a,T]
      ring
    · simp only [chartA,commonA,affineA,offset,rowVariance,one_div,inv_inv,K,s,a,T] at hp ⊢
      linear_combination hp
    · simp only [chartB,commonB,affineB,offset,rowVariance,one_div,inv_inv,K,s,a,T] at hq ⊢
      linear_combination hq
    · simp [dropAffine,a,T]
  · rintro ⟨⟨r,T,H,K⟩,⟨hr,e⟩,rfl⟩
    obtain ⟨u,w⟩ := affine_elimination e
    simp only [affineLocus,Set.mem_setOf_eq,dropAffine,inv_inv]
    refine ⟨inv_ne_zero hr,e.1,?_,w⟩
    linear_combination u

theorem affine_level_finite {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) : (affineLocus p m).Finite := by
  rw [affine_image]
  exact (full_level_finite hp hm _).image _

theorem affine_complex_isolation {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) {Z : Set AffinePoint}
    (he : ∀ z : AffinePoint, z.1 ≠ 0 → (z ∈ Z ↔ z ∈ affineLocus p m))
    {z : AffinePoint} (hz : z ∈ affineLocus p m) :
    ∃ U : Set AffinePoint, IsOpen U ∧ z ∈ U ∧ U ∩ Z = {z} := by
  have hf := affine_level_finite hp hm
  refine isolated_over_ratio Z Prod.fst continuous_fst z ((he z hz.1).mpr hz) hz.1 ?_ ?_
  · apply (hf.image Prod.fst).subset
    rintro r ⟨⟨y,hy,rfl⟩,hn⟩
    exact ⟨y,(he y hn).mp hy,rfl⟩
  · apply hf.subset
    rintro y ⟨hy,hr⟩
    exact (he y (hr.symm ▸ hz.1)).mp hy

#print axioms mixed_A_expansion
#print axioms mixB0
#print axioms mixB1
#print axioms mixA0
#print axioms mixA1
#print axioms mixA2
#print axioms mixed_coefficients
#print axioms mixed_exact
#print axioms mixed_bounded
#print axioms mixed_cross_normal
#print axioms cross_dominance
#print axioms mixed_slower
#print axioms TopMixed
#print axioms top_mixed
#print axioms tiny_factor
#print axioms fourth_close
#print axioms mixed_unit_exclusion
#print axioms mixed_pole_excluded
#print axioms mixed_no_pole
#print axioms all_level_projections
#print axioms winning_finiteness
#print axioms selected_roots_finite
#print axioms complex_isolation
#print axioms all_level_isolated
#print axioms physical_count
#print axioms full_level_finite
#print axioms AffinePoint
#print axioms affineLocus
#print axioms dropAffine
#print axioms affine_image
#print axioms affine_level_finite
#print axioms affine_complex_isolation

end
end MaisO51
