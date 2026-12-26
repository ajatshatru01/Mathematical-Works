import MaisO51.Pole
import MaisO51.LevelFibers

namespace MaisO51
noncomputable section

open Filter

variable {V : ValuationSubring SeqField}
local notation "v" => V.valuation
local notation "c" => seqConst

def TrivialOnConstants (W : ValuationSubring SeqField) : Prop :=
  ∀ x : ℂ, x ≠ 0 → W.valuation (seqConst x) = 1

theorem const_bound (hc : TrivialOnConstants V) (x : ℂ) : v (c x) ≤ 1 := by
  by_cases h : x = 0
  · simp [h]
  exact (hc x h).le

theorem cubic_bound {a b d e x : SeqField} (ha : v a ≠ 0)
    (hb : v b ≤ v a) (hd : v d ≤ v a) (he : v e ≤ v a)
    (h : a*x^3+b*x^2+d*x+e = 0) : v x ≤ 1 := by
  by_contra! hx
  have h1 : v x < v x^2 := by exact lt_self_pow₀ hx (by decide)
  have h2 : v x^2 < v x^3 := by
    exact pow_lt_pow_right₀ hx (by decide)
  have hp := hx.trans (h1.trans h2)
  have ha' : 0 < v a := V.valuation.pos_iff.mpr (V.valuation.ne_zero_iff.mp ha)
  have hu : v (b*x^2+d*x+e) < v (a*x^3) := by
    rw [map_mul,map_pow]
    apply Valuation.map_add_lt v
    · apply Valuation.map_add_lt v
      · rw [map_mul,map_pow]
        exact (mul_le_mul_of_nonneg_right hb (zero_le_one.trans (hx.trans h1).le)).trans_lt (mul_lt_mul_of_pos_left h2 ha')
      · rw [map_mul]
        exact (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hx.le)).trans_lt (mul_lt_mul_of_pos_left (h1.trans h2) ha')
    · exact he.trans_lt (lt_mul_of_one_lt_right ha' hp)
  rw [show b*x^2+d*x+e = -(a*x^3) by linear_combination h,Valuation.map_neg] at hu
  exact (lt_irrefl _) hu

theorem common_bound (hc : TrivialOnConstants V) {s x : ℂ} (hs : s ≠ 1)
    (hx : x ≠ 0) {T H : SeqField} (ht : 1 < v T)
    (e : chartE .common (c s) (c x) H T = 0) : v H ≤ 1 := by
  let q := 1-s
  have hq : q ≠ 0 := sub_ne_zero.mpr hs.symm
  let a := c (q^2/(3*x^2))*(c x+T)
  have ha : v a = v T := by
    unfold a
    rw [map_mul,hc _ (div_ne_zero (pow_ne_zero _ hq)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))),one_mul,
      Valuation.map_add_eq_of_lt_right _ ((const_bound hc x).trans_lt ht)]
  apply cubic_bound (V := V) (a := a) (b := c (s*q)) (d := c (-2))
    (e := c (q*x+1+s)-c q*T)
  · rw [ha]
    exact ne_of_gt (lt_trans zero_lt_one ht)
  · rw [ha]; exact (const_bound hc _).trans ht.le
  · rw [ha]; exact (const_bound hc _).trans ht.le
  · rw [ha]
    apply Valuation.map_sub_le v ((const_bound hc _).trans ht.le)
    rw [map_mul,hc q hq,one_mul]
  · simp only [a,q,map_add,map_sub,map_one,map_div₀,map_mul,map_pow,map_ofNat,map_neg]
    dsimp [chartE] at e
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    linear_combination e

theorem transport_level {i : WeakKind} {s w L m : ℂ} {r T H K : ℕ → ℂ}
    (h : ∀ n, StationaryLevel i s w L m (r n) (H n) (K n) (T n)) :
    StationaryLevel i (c s) (c w) (c L) (c m) (seqVal r) (seqVal H) (seqVal K) (seqVal T) := by
  cases i <;> refine ⟨?_,?_,?_,?_⟩ <;>
    apply Germ.coe_eq.mpr <;> apply Eventually.of_forall <;> intro n <;>
    first | exact (h n).1 | exact (h n).2.1 | exact (h n).2.2.1 | exact (h n).2.2.2

theorem val_nonneg (V : ValuationSubring SeqField) (x : SeqField) : V.valuation x ≥ 0 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  exact (V.valuation.pos_iff.mpr h).le

theorem bounded_mul {a b : SeqField} (ha : v a ≤ 1) (hb : v b ≤ 1) : v (a*b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one₀ ha (val_nonneg V _) hb

theorem bounded_pow {a : SeqField} (ha : v a ≤ 1) (n : ℕ) : v (a^n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ (val_nonneg V _) ha

theorem common_B_bound (hc : TrivialOnConstants V) {s x : ℂ} (hs : s ≠ 1)
    (hx : x ≠ 0) {T H : SeqField} (ht : 1 < v T)
    (e : chartE .common (c s) (c x) H T = 0) :
    v (chartB .common (c s) (c x) H) ≤ 1 := by
  have hh := common_bound hc hs hx ht e
  let q := 1-s
  have eq : chartB .common (c s) (c x) H =
      c (affineB q x 0) - c q*H + c (q^2/(12*x^2))*H^4 := by
    simp only [q,chartB,commonB,affineB,offset,rowVariance,map_add,map_sub,
      map_mul,map_pow,map_div₀,map_zero,map_ofNat,map_one]
    rw [div_mul_eq_mul_div]
    ring
  rw [eq]
  exact V.valuation.map_add_le (V.valuation.map_sub_le (const_bound hc _) (bounded_mul (const_bound hc _) hh))
    (bounded_mul (const_bound hc _) (bounded_pow hh _))

theorem mixed_impossible (hc : TrivialOnConstants V) {a b d e f g j l u : ℂ}
    {K T B : SeqField} (ha : a ≠ 0) (hg : g ≠ 0) (hl : l ≠ 0)
    (ht : 1 < v T) (hb : v B ≤ 1)
    (P : c a*K^2+c b*K+c d+B = c l*T)
    (Q : c g*T*K+c e*K^2+c f*K+(c j+c u*T) = 0) : False := by
  have eq : v (c l*T) = v T := by rw [map_mul,hc l hl,one_mul]
  have hk : 1 < v K := by
    by_contra! h
    apply (not_le.mpr ht)
    rw [← eq,← P]
    exact V.valuation.map_add_le (V.valuation.map_add_le (V.valuation.map_add_le
      (bounded_mul (const_bound hc _) (bounded_pow h 2))
      (bounded_mul (const_bound hc _) h)) (const_bound hc _)) hb
  have hk2 : v K < v K^2 := lt_self_pow₀ hk (by decide)
  have hk' : v (c a*K^2) = v K^2 := by rw [map_mul,hc a ha,one_mul,map_pow]
  have he : v K^2 = v T := by
    rw [← eq,← P,add_assoc,add_assoc,Valuation.map_add_eq_of_lt_left]
    · exact hk'.symm
    rw [hk']
    exact V.valuation.map_add_lt (by
      rw [map_mul]
      exact (mul_le_of_le_one_left (val_nonneg V _) (const_bound hc b)).trans_lt hk2)
      (V.valuation.map_add_lt ((const_bound hc d).trans_lt (hk.trans hk2)) (hb.trans_lt (hk.trans hk2)))
  have hgt : v T < v (c g*T*K) := by
    rw [map_mul,map_mul,hc g hg,one_mul]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans ht) hk
  have hlt : v (c e*K^2+c f*K+(c j+c u*T)) < v (c g*T*K) := by
    refine lt_of_le_of_lt (V.valuation.map_add_le (V.valuation.map_add_le ?_ ?_) (V.valuation.map_add_le ((const_bound hc j).trans ht.le) (by rw [map_mul]; exact mul_le_of_le_one_left (val_nonneg V _) (const_bound hc _)))) hgt
    · rw [map_mul,map_pow,he]
      exact mul_le_of_le_one_left (val_nonneg V _) (const_bound hc _)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (val_nonneg V _) (const_bound hc _)).trans (hk2.le.trans_eq he)
  rw [show c e*K^2+c f*K+(c j+c u*T) = -(c g*T*K) by linear_combination Q,Valuation.map_neg] at hlt
  exact lt_irrefl _ hlt

instance seqCharZero : CharZero SeqField where
  cast_injective := by
    intro n m h
    apply Nat.cast_injective (R := ℂ)
    apply seqConst.injective
    simpa using h

theorem mixed_B_identity {F : Type} [Field F] [CharZero F] {x : F} (hx : x ≠ 0)
    (s k : F) :
    let q := 1-s
    chartB .mixed s x k = q^2/2*k^2 + (-2*q^2*x/3-q)*k +
      (q^2*x^2/4-q^2/2+2*q*x/3+q) := by
  dsimp [chartB,commonB,affineB,offset,rowVariance]
  apply (mul_left_cancel₀ (show (12:F)*x^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))
  simp only [mul_sub,mul_add]
  field_simp [hx]
  ring

theorem no_scale_pole (hc : TrivialOnConstants V) {s w L m r : ℂ} {H K T : SeqField}
    (hs : s ≠ 1) (hw : w ≠ 0) (hr : r ≠ 0)
    (hl : (1+w)*(1-s)/3-m ≠ 0)
    (hl' : (1+w)*(1-s)/3-m-w*((1-s)/2)^2 ≠ 0)
    (ht : 1 < v T) {i : WeakKind}
    (h : StationaryLevel i (c s) (c w) (c L) (c m) (c r) H K T) : False := by
  obtain ⟨e,f,_,b⟩ := h
  let C := (1+w)*(1-s)/3-m
  let q := 1-s
  have hn : q ≠ 0 := sub_ne_zero.mpr hs.symm
  let x := 1/r
  have hx : x ≠ 0 := one_div_ne_zero hr
  have a := common_B_bound hc hs hr ht e
  have u : 1/c r = c x := by simp [x]
  rw [u] at b f
  have contradiction (d : ℂ) (hd : d ≠ 0) (y : SeqField) (hy : v y ≤ 1)
      (he : chartB .common (c s) (c r) H + c w*y = c (2*d)*T) : False := by
    have hh := V.valuation.map_add_le a (bounded_mul (const_bound hc w) hy)
    rw [he,map_mul,hc _ (mul_ne_zero (by norm_num) hd),one_mul] at hh
    exact (not_le.mpr ht) hh
  cases i with
  | common =>
    apply contradiction C hl _ (common_B_bound hc hs hx ht f)
    simp only [C,map_mul,map_add,map_sub,map_one,map_ofNat,map_div₀]
    exact sub_eq_zero.mp b
  | affine =>
    apply contradiction (C-w*(q/2)^2) hl' _ (const_bound hc (2*rowVariance q*x))
    dsimp [chartB,affineB,offset,rowVariance] at b
    dsimp [chartE] at f
    simp only [C,q,chartB,rowVariance,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow,map_div₀]
    linear_combination b - c w*(1-c s)/2*f
  | mixed =>
    rw [mixed_B_identity (show c x ≠ 0 from (map_ne_zero_iff c seqConst.injective).mpr hx)] at b
    apply mixed_impossible hc (a := w*(q^2/2)) (b := w*(-2*q^2*x/3-q))
      (d := w*(q^2*x^2/4-q^2/2+2*q*x/3+q)) (e := q) (f := -q^2*x-2)
      (g := q^2) (j := q^2*x^2/3+q*x-q+2) (l := 2*C) (u := -2*q^2*x/3-q)
      (K := K) (mul_ne_zero hw (div_ne_zero (pow_ne_zero _ hn) (by norm_num)))
      (pow_ne_zero _ hn) (mul_ne_zero (by norm_num) hl) ht a
    · simp only [C,q,map_add,map_mul,map_pow,map_div₀,map_sub,map_neg,map_one,map_ofNat]
      linear_combination b
    · dsimp [chartE] at f
      simp only [q,map_add,map_mul,map_pow,map_div₀,map_sub,map_neg,map_one,map_ofNat]
      linear_combination f

theorem finite_scales {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m)
    (i : WeakKind) (r : ℂ) (hr : r ≠ 0) : (scaleSet (levelLocus p m i) r).Finite := by
  by_contra hi
  let Z := scaleSet (levelLocus p m i) r
  let j := Set.Infinite.natEmbedding Z hi
  let T : ℕ → ℂ := fun n => (j n).val
  have ht : Function.Injective T := fun _ _ h => j.injective (Subtype.ext h)
  have aux (n : ℕ) : ∃ h k, (r,T n,h,k) ∈ levelLocus p m i := (j n).property
  choose H K he using aux
  have sol := transport_level (r := fun _ => r) (T := T) (H := H) (K := K)
    (i := i) (s := p.S) (w := p.I) (L := p.lam) (m := m) (fun n => (he n).2)
  obtain ⟨V,hc,hT⟩ := seq_pole T ht
  obtain ⟨a,b⟩ := level_bounds hp ((selected_minimum hp).mpr hm)
  have d := (vVal_bounds hp.1.1 hp.1.2.1)
  have l : (1+p.I)*(1-p.S)/3-m ≠ 0 := by
    unfold qVal at a
    linarith [hp.1.2.1]
  have w : (1+p.I)*(1-p.S)/3-m-p.I*((1-p.S)/2)^2 ≠ 0 := by
    have hv := mul_pos hp.1.2.2 d.1
    unfold vVal muVal qVal at b hv
    linarith
  apply no_scale_pole (V := V) hc (s := p.S) (w := p.I) (L := p.lam) (m := m)
    (by exact_mod_cast hp.1.2.1.ne) (by exact_mod_cast hp.1.2.2.ne') hr _ _ hT sol
  · simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.ofReal_ne_zero.mpr l
  · simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr w

theorem finite_fixed_ratio {p : Parameters} (hp : Admissible p) {m : ℝ} (hm : MinimumAt p m)
    (i : WeakKind) (r : ℂ) (hr : r ≠ 0) : {z ∈ levelLocus p m i | z.1 = r}.Finite :=
  finite_ratio_slice hp r (finite_scales hp hm i r hr)

#print axioms TrivialOnConstants
#print axioms const_bound
#print axioms cubic_bound
#print axioms common_bound
#print axioms transport_level
#print axioms val_nonneg
#print axioms bounded_mul
#print axioms bounded_pow
#print axioms common_B_bound
#print axioms mixed_impossible
#print axioms seqCharZero
#print axioms mixed_B_identity
#print axioms no_scale_pole
#print axioms finite_scales
#print axioms finite_fixed_ratio

def NoRatioPole (p : Parameters) (m : ℝ) (i : WeakKind) : Prop :=
  ∀ (V : ValuationSubring SeqField), TrivialOnConstants V →
  ∀ r H K T : SeqField, 1 < V.valuation r →
    StationaryLevel i (c p.S) (c p.I) (c p.lam) (c m) r H K T → False

theorem projections_of_no_pole {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) {i : WeakKind} (h : NoRatioPole p m i) :
    FiniteProjections p m i := by
  constructor
  · by_contra hi
    let Z := Prod.fst '' levelLocus p m i
    let j := Set.Infinite.natEmbedding Z hi
    let r : ℕ → ℂ := fun n => (j n).val
    have hr : Function.Injective r := fun _ _ he => j.injective (Subtype.ext he)
    have aux (n : ℕ) : ∃ t a b, (r n,t,a,b) ∈ levelLocus p m i := by
      obtain ⟨⟨x,t,a,b⟩,hx,he⟩ := (j n).property
      change x = r n at he
      subst x
      exact ⟨t,a,b,hx⟩
    choose T H K he using aux
    obtain ⟨W,hc,hu⟩ := seq_pole r hr
    exact h W hc _ _ _ _ hu (transport_level (r := r) (T := T) (H := H) (K := K)
      (fun n => (he n).2))
  · rintro r ⟨a,ha,rfl⟩
    exact finite_scales hp hm i _ (Complex.ofReal_ne_zero.mpr ha.ne')

theorem isolated_clearing {p : Parameters} (hp : Admissible p) {m : ℝ}
    (hm : MinimumAt p m) {i : WeakKind} (h : NoRatioPole p m i)
    {Z : Set LevelPoint} (he : ∀ z : LevelPoint, z.1 ≠ 0 → (z ∈ Z ↔ z ∈ levelLocus p m i))
    {z : LevelPoint} (hz : z ∈ levelLocus p m i) :
    ∃ U : Set LevelPoint, IsOpen U ∧ z ∈ U ∧ U ∩ Z = {z} := by
  refine isolated_over_ratio Z Prod.fst continuous_fst z ((he z hz.1).mpr hz) hz.1 ?_ ?_
  · apply (projections_of_no_pole hp hm h).1.subset
    rintro r ⟨⟨y,hy,rfl⟩,hn⟩
    exact ⟨y,(he y hn).mp hy,rfl⟩
  · apply (finite_fixed_ratio hp hm i z.1 hz.1).subset
    rintro y ⟨hy,hr⟩
    exact ⟨(he y (hr.symm ▸ hz.1)).mp hy,hr⟩

theorem winners_finite_of_no_pole
    (h : ∀ p, Admissible p → ∀ m, MinimumAt p m → ∀ i, NoRatioPole p m i)
    {p : Parameters} (hp : Admissible p) : (representatives p).Finite ∧ (winners p).Finite :=
  finite_from_projections (fun a ha m hm i =>
    projections_of_no_pole ha hm (h a ha m hm i)) hp

#print axioms NoRatioPole
#print axioms projections_of_no_pole
#print axioms isolated_clearing
#print axioms winners_finite_of_no_pole

end
end MaisO51
