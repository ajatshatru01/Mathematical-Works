import MaisO51.FixedScale

namespace MaisO51
noncomputable section

variable {V : ValuationSubring SeqField}
local notation "v" => V.valuation
local notation "c" => seqConst

theorem small_signal_common (hc : TrivialOnConstants V) {s : ℂ} (hs : s ≠ 1)
    {x H T : SeqField} (hx : x ≠ 0) (hx' : v x < 1) (ht : 1 < v T)
    (e : chartE .common (c s) x H T = 0) :
    v H ≤ 1 ∧ v (H^3/x^2) ≤ 1 := by
  let q := 1-s
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  let a := c (q^2/3)*(x+T)/x^2
  have ha : v a = v T / v x^2 := by
    unfold a
    rw [Valuation.map_div,map_mul,hc _ (div_ne_zero (pow_ne_zero _ hq)
      (by norm_num)),one_mul,Valuation.map_add_eq_of_lt_right _ (hx'.trans ht), map_pow]
  have ht' : v T ≤ v a := by
    rw [ha,le_div_iff₀ (pow_pos (V.valuation.pos_iff.mpr hx) 2)]
    exact mul_le_of_le_one_right (val_nonneg V _) (pow_le_one₀ (val_nonneg V _) hx'.le)
  let d := c q*x + c (1+s) - c q*T
  have hd : v d ≤ v T := by
    apply V.valuation.map_sub_le
    · exact (V.valuation.map_add_le (bounded_mul (const_bound hc _) hx'.le)
        (const_bound hc _)).trans ht.le
    rw [map_mul,hc q hq,one_mul]
  have he : a*H^3+c (s*q)*H^2+c (-2)*H+d = 0 := by
    simp only [a,d,q,map_add,map_sub,map_neg,map_mul,map_pow,map_one,map_ofNat,map_div₀]
    dsimp [chartE] at e
    field_simp at e ⊢
    linear_combination e
  have hh := cubic_bound (V := V) (ne_of_gt (zero_lt_one.trans (ht.trans_le ht')))
    ((const_bound hc _).trans (ht.le.trans ht')) ((const_bound hc _).trans (ht.le.trans ht'))
    (hd.trans ht') he
  have hu : v (a*H^3) ≤ v T := by
    rw [show a*H^3 = -(c (s*q)*H^2+c (-2)*H+d) by linear_combination he,Valuation.map_neg]
    exact V.valuation.map_add_le ((V.valuation.map_add_le
      (bounded_mul (const_bound hc _) (bounded_pow hh 2))
      (bounded_mul (const_bound hc _) hh)).trans ht.le) hd
  refine ⟨hh,?_⟩
  rw [map_mul,ha,div_mul_eq_mul_div,mul_div_assoc] at hu
  rw [Valuation.map_div,map_pow _ x]
  exact le_of_mul_le_mul_left (hu.trans_eq (mul_one _).symm) (zero_lt_one.trans ht)

theorem small_signal_mixed (hc : TrivialOnConstants V) {s : ℂ} (hs : s ≠ 1)
    {x K T : SeqField} (hx : v x ≤ 1) (ht : 1 < v T)
    (e : chartE .mixed (c s) x K T = 0) :
    v K ≤ 1 ∨ v K = v T := by
  let q := 1-s
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  let b := c (q^2)*T - (c (q^2)*x + c 2)
  let d := c (q^2/3)*x^2 + c q*x + c (2-q) - (c (2*q^2/3)*x+c q)*T
  have hb : v b = v T := by
    have he : v (c (q^2)*T) = v T := by rw [map_mul,hc _ (pow_ne_zero _ hq),one_mul]
    unfold b
    rw [Valuation.map_sub_eq_of_lt_left]
    · exact he
    rw [he]
    exact (V.valuation.map_add_le (bounded_mul (const_bound hc _) hx)
      (const_bound hc _)).trans_lt ht
  have hd : v d ≤ v T := by
    apply V.valuation.map_sub_le
    · exact (V.valuation.map_add_le (V.valuation.map_add_le
        (bounded_mul (const_bound hc _) (bounded_pow hx 2))
        (bounded_mul (const_bound hc _) hx)) (const_bound hc _)).trans ht.le
    rw [map_mul]
    exact mul_le_of_le_one_left (val_nonneg V _) (V.valuation.map_add_le
      (bounded_mul (const_bound hc _) hx) (const_bound hc _))
  have he : c q*K^2 + b*K = -d := by
    simp only [b,d,q,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_div₀]
    dsimp [chartE] at e
    linear_combination e
  rcases le_or_gt (v K) 1 with hk | hk
  · exact Or.inl hk
  right
  have hlt : v (c q*K^2+b*K) < v (b*K) := by
    rw [he,Valuation.map_neg,map_mul,hb]
    exact hd.trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans ht) hk)
  have eq : v (c q*K^2) = v (b*K) := by
    by_contra ne
    rw [Valuation.map_add_of_distinct_val _ ne] at hlt
    exact (not_lt_of_ge (le_max_right _ _)) hlt
  rw [map_mul,hc q hq,one_mul,map_pow,pow_two,map_mul,hb] at eq
  exact mul_right_cancel₀ (ne_of_gt (zero_lt_one.trans hk)) eq

theorem bounded_sub {a b : SeqField} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a-b) ≤ 1 := V.valuation.map_sub_le ha hb

theorem bounded_add {a b : SeqField} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a+b) ≤ 1 := V.valuation.map_add_le ha hb

theorem bounded_div_const (hc : TrivialOnConstants V) {a : SeqField}
    (ha : v a ≤ 1) (z : ℂ) : v (a/c z) ≤ 1 := by
  rw [div_eq_mul_inv,← map_inv₀]
  exact bounded_mul ha (const_bound hc z⁻¹)

theorem bound_small_moments (hc : TrivialOnConstants V) {s : ℂ} {x H : SeqField}
    (hx : v x ≤ 1) (hh : v H ≤ 1) (hu : v (H^3/x^2) ≤ 1) :
    v (chartA .common (c s) x H) ≤ 1 ∧ v (chartB .common (c s) x H) ≤ 1 := by
  let q := 1-s
  have hq := const_bound hc q
  have hv := const_bound hc (rowVariance q)
  have h1 := const_bound hc 1
  have h2 := const_bound hc 2
  have hq2 := const_bound hc (q^2/12)
  have ho := bounded_add (bounded_sub hh h1)
    (bounded_div_const hc (bounded_mul hq (bounded_sub h1 hx)) 2)
  have ha := bounded_add (bounded_mul hv (bounded_add (bounded_pow hx 2) h1)) (bounded_pow ho 2)
  have hb := bounded_sub (bounded_mul (bounded_mul h2 hv) hx) (bounded_mul hq ho)
  have h4 := bounded_mul (bounded_mul hq2 hu) hh
  have h3 := bounded_div_const hc
    (bounded_mul (bounded_mul (const_bound hc s) hq) (bounded_pow hh 3)) 3
  have hn := bounded_sub (bounded_sub ha h3) (bounded_mul h4 hx)
  have hm := bounded_add hb h4
  simp only [q,rowVariance,map_sub,map_add,map_one,map_ofNat,map_div₀,map_pow] at hn hm
  by_cases he : x = 0
  · subst x
    simpa [chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset] using And.intro hn hm
  have ea : (1-c s)^2/(12:SeqField)*(H^3/x^2)*H*x = (1-c s)^2*H^4/(12*x) := by
    field_simp
    ring
  have eb : (1-c s)^2/(12:SeqField)*(H^3/x^2)*H = (1-c s)^2*H^4/(12*x^2) := by
    field_simp
    ring
  rw [ea] at hn
  rw [eb] at hm
  exact ⟨hn,hm⟩

theorem pole_linear_contradiction (hc : TrivialOnConstants V) {d C : ℂ}
    (hd : d ≠ 0) (hne : C ≠ d) {r T : SeqField} (hr : 1 < v r)
    (hp : v (c d*r^2 - c C*T^2) ≤ 1)
    (hq : v (c d*r - c C*T) ≤ 1) : False := by
  have hr' : v (c d*r) = v r := by rw [map_mul,hc _ hd,one_mul]
  have e : v (c C*T) = v r := by
    have he := hq.trans_lt hr
    rw [← hr',Valuation.map_sub_swap] at he
    exact (V.valuation.map_eq_of_sub_lt he).trans hr'
  have hC : C ≠ 0 := by
    rintro rfl
    simp at e
    exact (zero_lt_one.trans hr).ne e
  rw [map_mul,hc _ hC,one_mul] at e
  have j : v (c (C-d)*r^2) ≤ v r := by
    have hu := V.valuation.map_sub_le
      (show v (c C*(c d*r^2-c C*T^2)) ≤ v r by
        rw [map_mul,hc _ hC,one_mul]; exact hp.trans hr.le)
      (show v ((c d*r+c C*T)*(c d*r-c C*T)) ≤ v r by
        rw [map_mul]
        apply le_trans (mul_le_of_le_one_right (val_nonneg V _) hq)
        apply V.valuation.map_add_le hr'.le
        rw [map_mul,hc _ hC,one_mul,e])
    rw [show c C*(c d*r^2-c C*T^2)-(c d*r+c C*T)*(c d*r-c C*T) =
        c d*(c (C-d)*r^2) by rw [map_sub]; ring,map_mul,hc _ hd,one_mul] at hu
    exact hu
  rw [map_mul,hc _ (sub_ne_zero.mpr hne),one_mul,map_pow] at j
  exact (not_le.mpr (lt_self_pow₀ hr (by decide : 1 < (2:ℕ)))) j

theorem small_scale_affine (hc : TrivialOnConstants V) {s d C : ℂ} (hs : s ≠ 1)
    (hd : d ≠ 0) {x H T : SeqField} (hx : x ≠ 0) (hx' : v x < 1) (ht : v T ≤ 1)
    (hp : v (chartA .common (c s) x H + c d*x⁻¹^2 - c C*T^2) ≤ 1)
    (hq : chartB .common (c s) x H + c (2*d)*x⁻¹ - c (2*C)*T = 0) : False := by
  let q := 1-s
  let a := q^2/12
  have ha : a ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hs.symm)) (by norm_num)
  let b := c (2*C)*T*x - c (2*d) - (c (2*rowVariance q)*x -
    c q*(-1+c q*(1-x)/2))*x
  have h1 : v (1:SeqField) ≤ 1 := le_of_eq (map_one _)
  have hb : v b ≤ 1 := by
    have hh := bounded_div_const hc (bounded_mul (const_bound hc q)
      (bounded_sub h1 hx'.le)) 2
    rw [map_ofNat] at hh
    exact bounded_sub (bounded_sub (bounded_mul (bounded_mul (const_bound hc _) ht) hx'.le)
      (const_bound hc _)) (bounded_mul (bounded_sub (bounded_mul (const_bound hc _) hx'.le)
      (bounded_mul (const_bound hc _) (bounded_add (by rw [Valuation.map_neg]; exact h1) hh))) hx'.le)
  have eq : c a*(H^4/x) = b + c q*x*H := by
    simp only [a,b,q,chartB,commonB,affineB,offset,rowVariance,map_pow,map_mul,map_div₀,
      map_add,map_sub,map_one,map_ofNat] at hq ⊢
    rw [show 2*c d*x⁻¹ = 2*c d/x by rw [div_eq_mul_inv]] at hq
    have hq' := congrArg (fun y => x*y) hq
    dsimp at hq'
    rw [mul_sub,mul_add,mul_div_cancel₀ _ hx] at hq'
    simp only [mul_add] at hq'
    rw [show x*((1-c s)^2*H^4/(12*x^2)) = (1-c s)^2/12*(H^4/x) by field_simp; ring] at hq'
    linear_combination hq'
  have hh : v H ≤ 1 := by
    apply le_of_not_gt
    intro hlarge
    have e := V.valuation.map_add_le (hb.trans hlarge.le)
      (show v (c q*x*H) ≤ v H by
        rw [map_mul]
        exact mul_le_of_le_one_left (val_nonneg _ _) (bounded_mul (const_bound hc _) hx'.le))
    rw [← eq,map_mul,hc _ ha,one_mul,Valuation.map_div,map_pow] at e
    have j := (div_le_iff₀ (V.valuation.pos_iff.mpr hx)).mp e
    exact (not_le.mpr (lt_self_pow₀ hlarge (by decide : 1 < (4:ℕ))))
      (j.trans (mul_le_of_le_one_right (val_nonneg _ _) hx'.le))
  have hu := bounded_add hb (bounded_mul (bounded_mul (const_bound hc q) hx'.le) hh)
  rw [← eq] at hu
  have hA : v (chartA .common (c s) x H) ≤ 1 := by
    have ho := bounded_add (bounded_sub hh (const_bound hc 1))
      (bounded_div_const hc (bounded_mul (const_bound hc q)
        (bounded_sub (const_bound hc 1) hx'.le)) 2)
    have z := bounded_sub (bounded_sub (bounded_add (bounded_mul (const_bound hc (rowVariance q))
      (bounded_add (bounded_pow hx'.le 2) (const_bound hc 1))) (bounded_pow ho 2))
      (bounded_div_const hc (bounded_mul (bounded_mul (const_bound hc s) (const_bound hc q))
        (bounded_pow hh 3)) 3)) hu
    simp only [a,q,rowVariance,map_pow,map_div₀,map_sub,map_one,map_ofNat] at z
    rw [show (1-c s)^2/12*(H^4/x) = (1-c s)^2*H^4/(12*x) by field_simp] at z
    exact z
  have z := bounded_sub (bounded_add hp (bounded_mul (const_bound hc C) (bounded_pow ht 2))) hA
  rw [sub_add_cancel,add_sub_cancel_left,map_mul,hc _ hd,one_mul,map_pow,map_inv₀] at z
  have hr := (one_lt_inv₀ (V.valuation.pos_iff.mpr hx)).mpr hx'
  exact (not_le.mpr (hr.trans (lt_self_pow₀ hr (by decide : 1 < (2:ℕ))))) z

theorem affine_elimination {F : Type} [Field F] [CharZero F]
    {s w L m x H K T : F} (e : StationaryLevel .affine s w L m x H K T) :
    let d := w*rowVariance (1-s)
    let C := (1-s)/3+d-m
    chartA .common s x H + d*x⁻¹^2 - C*T^2 = -(d+2*L) ∧
    chartB .common s x H + (2*d)*x⁻¹ - (2*C)*T = 0 := by
  obtain ⟨_,hk,hp,hq⟩ := e
  have he : K = 1-(1-s)*(T+1-1/x)/2 := by
    dsimp [chartE] at hk
    linear_combination -hk/2
  rw [he] at hp hq
  simp only [chartA,chartB,affineA,affineB,offset,rowVariance,one_div] at hp hq ⊢
  constructor
  · linear_combination hp
  · linear_combination hq

theorem affine_pole_excluded (hc : TrivialOnConstants V)
    {s w L m : ℂ} {x H K T : SeqField} (hs : s ≠ 1)
    (hd : w*rowVariance (1-s) ≠ 0) (hm : (1-s)/3 ≠ m)
    (hx : x ≠ 0) (hx' : v x < 1)
    (e : StationaryLevel .affine (c s) (c w) (c L) (c m) x H K T) : False := by
  let d := w*rowVariance (1-s)
  let C := (1-s)/3+d-m
  have ne : C ≠ d := by
    intro h
    exact hm (by unfold C at h; linear_combination h)
  have h : chartA .common (c s) x H + c d*x⁻¹^2 - c C*T^2 = -c (d+2*L) ∧
      chartB .common (c s) x H + c (2*d)*x⁻¹ - c (2*C)*T = 0 := by
    simpa only [C,d,rowVariance,map_add,map_sub,map_mul,map_div₀,map_one,map_ofNat,map_pow]
      using affine_elimination e
  have hu : v (chartA .common (c s) x H + c d*x⁻¹^2 - c C*T^2) ≤ 1 := by
    rw [h.1,Valuation.map_neg]
    exact const_bound hc _
  rcases le_or_gt (v T) 1 with ht | ht
  · exact small_scale_affine hc hs hd hx hx' ht hu h.2
  obtain ⟨hh,hb⟩ := small_signal_common hc hs hx hx' ht e.1
  obtain ⟨ha,hb'⟩ := bound_small_moments hc hx'.le hh hb
  have hr : 1 < v (x⁻¹) := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (V.valuation.pos_iff.mpr hx)).mpr hx'
  apply pole_linear_contradiction (T := T) hc hd ne hr
  · rw [show c d*x⁻¹^2-c C*T^2 = -c (d+2*L)-chartA .common (c s) x H by
        linear_combination h.1]
    exact bounded_sub (by rw [Valuation.map_neg]; exact const_bound hc _) ha
  · have hq := h.2
    rw [map_mul seqConst 2 d,map_mul seqConst 2 C,map_ofNat] at hq
    rw [show c d*x⁻¹-c C*T = -(chartB .common (c s) x H)/c 2 by
        rw [map_ofNat]; linear_combination hq/2]
    exact bounded_div_const hc (by rw [Valuation.map_neg]; exact hb') 2

theorem finite_affine {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m) :
    FiniteProjections p m .affine := by
  refine ⟨?_,?_⟩
  · by_contra hi
    let Z := Prod.fst '' levelLocus p m .affine
    let j := Set.Infinite.natEmbedding Z hi
    let r : ℕ → ℂ := fun n => (j n).val
    have hr : Function.Injective r := fun _ _ he => j.injective (Subtype.ext he)
    have aux (n : ℕ) : ∃ t a b, (r n,t,a,b) ∈ levelLocus p m .affine := by
      obtain ⟨⟨x,t,a,b⟩,hx,he⟩ := (j n).property
      change x = r n at he
      subst x
      exact ⟨t,a,b,hx⟩
    choose T H K he using aux
    obtain ⟨W,hc,hu⟩ := seq_pole (fun n => (r n)⁻¹) (inv_injective.comp hr)
    change 1 < W.valuation ((seqVal r)⁻¹) at hu
    have hn : seqVal r ≠ 0 := by
      have h0 := seq_trans r hr Polynomial.X Polynomial.X_ne_zero
      simpa [Polynomial.eval₂RingHom] using h0
    rw [map_inv₀,one_lt_inv₀ (W.valuation.pos_iff.mpr hn)] at hu
    have hd := (mul_pos hp.1.2.2 (vVal_bounds hp.1.1 hp.1.2.1).1).ne'
    have hM := ((winner_sublevel hp hm.choose_spec.1).trans (axis_benchmarks hp).1).trans_lt
      (vVal_bounds hp.1.1 hp.1.2.1).2
    rw [hm.choose_spec.2] at hM
    apply affine_pole_excluded (V := W) hc (s := p.S) (w := p.I) (m := m) (L := p.lam)
      (by exact_mod_cast hp.1.2.1.ne) _ _ hn hu
      (transport_level (r := r) (H := H) (K := K) (T := T) (fun n => (he n).2))
    · simpa only [rowVariance,vVal,muVal,qVal,Complex.ofReal_sub,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_mul,Complex.ofReal_pow] using
        Complex.ofReal_ne_zero.mpr hd
    · simpa only [qVal,Complex.ofReal_sub,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_ofNat] using
        (show ((qVal p.S/3 : ℝ) : ℂ) ≠ (m : ℂ) by exact_mod_cast hM.ne')
  · rintro r ⟨a,ha,rfl⟩
    exact finite_scales hp hm _ _ (Complex.ofReal_ne_zero.mpr ha.ne')

#print axioms small_signal_common
#print axioms small_signal_mixed
#print axioms bounded_sub
#print axioms bounded_add
#print axioms bounded_div_const
#print axioms bound_small_moments
#print axioms pole_linear_contradiction
#print axioms small_scale_affine
#print axioms affine_elimination
#print axioms affine_pole_excluded
#print axioms finite_affine

end
end MaisO51
