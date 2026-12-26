import MaisO51.Isolation

namespace MaisO51
noncomputable section

open MeasureTheory

variable {F : Type} [Field F]

def rowVariance (q : F) := q/3 - (q/2)^2

def offset (q x h : F) := h-1+q*(1-x)/2

def affineA (q x h : F) :=
  rowVariance q*(x^2+1) + offset q x h ^ 2

def affineB (q x h : F) :=
  2*rowVariance q*x - q*offset q x h

def commonA (s q x h : F) :=
  affineA q x h - s*q*h^3/3 - q^2*h^4/(12*x)

def commonB (q x h : F) :=
  affineB q x h + q^2*h^4/(12*x^2)

def chartA (i : WeakKind) (s x h : F) : F :=
  let q := 1-s
  match i with
  | .affine => affineA q x h
  | .common => commonA s q x h
  | .mixed => commonA s q x h + q^2*(h-x)^4/(12*x)

def chartB (i : WeakKind) (s x h : F) : F :=
  let q := 1-s
  match i with
  | .affine => affineB q x h
  | .common => commonB q x h
  | .mixed => commonB q x h - q^2*(h-x)^3*(3*x+h)/(12*x^2)

variable {S x h T : ℝ}

set_option maxHeartbeats 1600000 in
theorem chart_formula (hx : x ≠ 0) (S h : ℝ) (i : WeakKind) :
    momentFormula (branchTable (weakCode i)) S x (-1) (1-h) = chartA i S x h ∧
    momentSlope (branchTable (weakCode i)) S x (-1) (1-h) = chartB i S x h := by
  cases i <;> constructor <;>
    norm_num [momentFormula,momentSlope,weakCode,branchTable,branchPower,codeAt,
      chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,qVal] <;>
    field_simp <;> ring

theorem row_truncated (hs : 0 < S) (ht : S < 1) (hx : x ≠ 0) (h : ℝ) :
    rowA S x h = momentFormula truncatedTable S x (-1) (1-h) ∧
    rowB S x h = momentSlope truncatedTable S x (-1) (1-h) := by
  rw [← prediction_formula hs ht hx (by norm_num : (-1 : ℝ) ≠ 0),
    ← cross_formula hs ht hx (by norm_num : (-1 : ℝ) ≠ 0)]
  unfold rowA rowB predictionMoment crossMoment
  rw [← integral_const_mul]
  constructor <;> apply integral_congr_ae <;> filter_upwards with z <;>
    simp only [normalizedOutput,truncPow,← mul_assoc] <;>
    rw [show x*z.1-z.2+1-h = 1-h+x*z.1+ -1*z.2 by ring]

theorem chart_values (hs : 0 < S) (ht : S < 1) (hx : x ≠ 0) {i : WeakKind}
    (hi : closedChamber (weakCode i) x (-1) (1-h)) :
    rowA S x h = chartA i S x h ∧ rowB S x h = chartB i S x h := by
  obtain ⟨a,b⟩ := formula_match (x := (x,-1,1-h)) S hx (by norm_num) hi
  obtain ⟨c,d⟩ := row_truncated hs ht hx h
  obtain ⟨e,f⟩ := chart_formula hx S h i
  exact ⟨c.trans (a.1.symm.trans e),d.trans (b.1.symm.trans f)⟩

theorem chart_bias_transfer (hs : 0 < S) (ht : S < 1) (hx : x ≠ 0) {i : WeakKind}
    (hi : closedChamber (weakCode i) x (-1) (1-h))
    (hm : IsLocalMin (fun u => rowA S x u - T*rowB S x u) h) :
    HasDerivAt (fun u => chartA i S x u - T*chartB i S x u) 0 h := by
  obtain ⟨a,b⟩ := formula_match (x := (x,-1,1-h)) S hx (by norm_num) hi
  obtain ⟨_,_,_,d,hf,hg⟩ := match_sub a (match_mul (match_self (contDiffAt_const (c := T))) b)
  have path : HasDerivAt (fun u : ℝ => (x,(-1 : ℝ),1-u)) (0,0,-1) h :=
    (hasDerivAt_const h x).prodMk ((hasDerivAt_const h (-1 : ℝ)).prodMk
      ((hasDerivAt_id' h).const_sub 1))
  have f : HasDerivAt (fun u => chartA i S x u - T*chartB i S x u) (d (0,0,-1)) h := by
    apply (hf.comp_hasDerivAt h path).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u => by
      simp only [Function.comp_apply,(chart_formula hx S u i).1,(chart_formula hx S u i).2]
  have g : HasDerivAt (fun u => rowA S x u - T*rowB S x u) (d (0,0,-1)) h := by
    apply (hg.comp_hasDerivAt h path).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u => by
      simp only [Function.comp_apply,(row_truncated hs ht hx u).1,(row_truncated hs ht hx u).2]
  exact (g.deriv.symm.trans hm.deriv_eq_zero) ▸ f

def chartE (i : WeakKind) (s x h T : F) : F :=
  let q := 1-s
  let e := q*(x-T)+1+s-2*h
  match i with
  | .affine => e
  | .common => e+s*q*h^2+q^2*(x+T)*h^3/(3*x^2)
  | .mixed => q*h^2+(T*q^2-q^2*x-2)*h+q^2*x^2/3+q*x-q+2-2*T*q^2*x/3-T*q

set_option maxHeartbeats 1600000 in
theorem chart_deriv (hx : x ≠ 0) (i : WeakKind) (S h T : ℝ) :
    HasDerivAt (fun u => chartA i S x u - T*chartB i S x u) (-chartE i S x h T) h := by
  let q := 1-S
  have idh := hasDerivAt_id' h
  have ofd := (idh.sub_const 1).add_const (q*(1-x)/2)
  have ad := (ofd.pow 2).const_add (rowVariance q*(x^2+1))
  have bd := (ofd.const_mul q).const_sub (2*rowVariance q*x)
  have ca := (ad.sub (((idh.pow 3).const_mul (S*q)).div_const 3)).sub
    (((idh.pow 4).const_mul (q^2)).div_const (12*x))
  have cb := bd.add (((idh.pow 4).const_mul (q^2)).div_const (12*x^2))
  have ma := ca.add ((((idh.sub_const x).pow 4).const_mul (q^2)).div_const (12*x))
  have mb := cb.sub (((((idh.sub_const x).pow 3).const_mul (q^2)).mul
    (idh.const_add (3*x))).div_const (12*x^2))
  cases i with
  | affine =>
    convert ad.sub (bd.const_mul T) using 1
    dsimp [chartE,q]
    ring
  | common =>
    convert ca.sub (cb.const_mul T) using 1
    dsimp [chartE,q]
    field_simp
    ring
  | mixed =>
    convert ma.sub (mb.const_mul T) using 1
    dsimp [chartE,q]
    field_simp
    ring

theorem bias_zero (hs : 0 < S) (ht : S < 1) (hx : x ≠ 0) {i : WeakKind}
    (hi : closedChamber (weakCode i) x (-1) (1-h))
    (hm : IsLocalMin (fun u => rowA S x u - T*rowB S x u) h) :
    chartE i S x h T = 0 :=
  neg_eq_zero.mp ((chart_deriv hx i S h T).unique (chart_bias_transfer hs ht hx hi hm))

theorem winner_bias_minima {p : Parameters} (hp : Admissible p) {r k : ℝ}
    (hr : 0 < r) (ht : 0 < T) (hw : Winner p (scalePoint r h k T)) :
    IsLocalMin (fun u => rowA p.S r u - T*rowB p.S r u) h ∧
    IsLocalMin (fun u => rowA p.S (1/r) u - T*rowB p.S (1/r) u) k := by
  let m := loss p (scalePoint r h k T)
  have e := scale_identity hp hr ht h k m
  have he : loss p (scalePoint r h k T) - m = 0 := sub_self _
  rw [he,mul_zero] at e
  have g (u v : ℝ) := mul_nonneg (sq_nonneg T)
    (sub_nonneg.mpr (show m ≤ loss p (scalePoint r u v T) from hw _))
  constructor
  · apply Filter.Eventually.of_forall
    intro u
    have hu := g u k
    rw [scale_identity hp hr ht] at hu
    change rowA _ _ _ - _ ≤ rowA _ _ _ - _
    linarith only [e,hu]
  · apply Filter.Eventually.of_forall
    intro v
    have hv := g h v
    rw [scale_identity hp hr ht] at hv
    apply le_of_mul_le_mul_left _ hp.1.2.2
    dsimp
    linarith only [e,hv]

theorem affine_centered (he : chartE .affine S x h T = 0) :
    chartA .affine S x h - T*chartB .affine S x h =
      vVal S*(x^2+1) - T*(2*vVal S*x) - (qVal S/2)^2*T^2 := by
  dsimp [chartE] at he
  dsimp [chartA,chartB,affineA,affineB,offset,rowVariance,vVal,muVal,qVal]
  linear_combination ((1-S)*(x-T)+1+S-2*h)/4 * he

theorem normalized_code {a b t : ℝ} (ht : 0 < t) :
    closedChamber (rowCode a t b) (a/t) (-1) (1-(1-b/t)) := by
  have test (y : ℝ) : closedSide (decide (0 ≤ y)) (y/t) := by
    by_cases e : 0 ≤ y
    · simpa [closedSide,e] using div_nonneg e ht.le
    · simpa [closedSide,e] using div_nonpos_of_nonpos_of_nonneg (le_of_not_ge e) ht.le
  unfold closedChamber rowCode
  simp only [sub_sub_cancel]
  rw [← add_div,show b/t + -1 = (b + -t)/t by field_simp,
    show (b+a)/t + -1 = (b+a + -t)/t by field_simp]
  exact ⟨test _,test _,test _,test _⟩

def StationaryLevel (i : WeakKind) (s w L m r h k T : F) : Prop :=
  let C := (1+w)*(1-s)/3-m
  chartE .common s r h T = 0 ∧ chartE i s (1/r) k T = 0 ∧
  chartA .common s r h + w*chartA i s (1/r) k + 2*L - C*T^2 = 0 ∧
  chartB .common s r h + w*chartB i s (1/r) k - 2*C*T = 0

theorem chart_level {p : Parameters} (hp : Admissible p) {r k : ℝ}
    (hr : 0 < r) (ht : 0 < T) (hw : Winner p (scalePoint r h k T))
    (hc : closedChamber (weakCode .common) r (-1) (1-h)) {i : WeakKind}
    (hi : closedChamber (weakCode i) (1/r) (-1) (1-k)) :
    StationaryLevel i p.S p.I p.lam (loss p (scalePoint r h k T)) r h k T := by
  obtain ⟨u,v⟩ := winner_bias_minima hp hr ht hw
  have hh := bias_zero hp.1.1 hp.1.2.1 hr.ne' hc u
  have hk := bias_zero hp.1.1 hp.1.2.1 (one_div_pos.mpr hr).ne' hi v
  obtain ⟨a,b⟩ := chart_values hp.1.1 hp.1.2.1 hr.ne' hc
  obtain ⟨c,d⟩ := chart_values hp.1.1 hp.1.2.1 (one_div_pos.mpr hr).ne' hi
  have e := scale_stationary hp hr ht h k hw
  dsimp only at e
  rw [a,b,c,d] at e
  exact ⟨hh,hk,e⟩

theorem chart_level_complex {i : WeakKind} {s w L m r h k T : ℝ}
    (e : StationaryLevel i s w L m r h k T) :
    StationaryLevel i (s : ℂ) w L m r h k T := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := e
  cases i <;> simp only [StationaryLevel,chartE,chartA,chartB,commonA,commonB,
    affineA,affineB,offset,rowVariance] at * <;>
    refine ⟨?_,?_,?_,?_⟩ <;> first
      | simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
          Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat,
          Complex.ofReal_zero] using congrArg Complex.ofReal e₁
      | simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
          Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat,
          Complex.ofReal_zero] using congrArg Complex.ofReal e₂
      | simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
          Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat,
          Complex.ofReal_zero] using congrArg Complex.ofReal e₃
      | simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
          Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat,
          Complex.ofReal_zero] using congrArg Complex.ofReal e₄

theorem ordered_level {p : Parameters} (hp : Admissible p)
    {z : Config} (hz : Representative p z) (ho : z.w₂^2 ≤ z.w₁^2) :
    ∃ i r h k T, 0 < r ∧ 0 < T ∧ scalePoint r h k T = z ∧
      StationaryLevel i p.S p.I p.lam (loss p z) r h k T := by
  obtain ⟨r,T,h,k,hr,ht,rfl⟩ := winner_scale_coordinates hp hz
  let y : SignedPoint := ⟨-1,r/T,1/T,(1-h)/T,(1-k)/T⟩
  have hv : ChartValid y := ⟨Or.inl rfl,div_pos hr ht,one_div_pos.mpr ht⟩
  have ha : (scalePoint r h k T).w₁^2 = r/T := (chart_signals y hv).1
  have hb : (scalePoint r h k T).w₂^2 = (1/r)/T := by
    refine (chart_signals y hv).2.trans ?_
    dsimp [y]
    field_simp
    ring
  have he : -((scalePoint r h k T).w₁*(scalePoint r h k T).w₂) = 1/T := by
    unfold scalePoint
    rw [chart_cross y hv]
    simp [y]
  obtain ⟨⟨j,i⟩,⟨_,hch⟩,_⟩ := canonical_chart hp hz.1 hz.2.1
  cases j
  · simp only [InOrderedChart,Bool.false_eq_true,if_false] at hch
    have rows := hch.2
    rw [ha,hb,he] at rows
    obtain ⟨_,_,_,_,_,_,_,ca,cb,_⟩ := rows
    have aux (a b : ℝ) (l : WeakKind)
        (e : rowCode (a/T) (1/T) ((1-b)/T) = weakCode l) :
        closedChamber (weakCode l) a (-1) (1-b) := by
      have hh := normalized_code (a := a/T) (b := (1-b)/T) (one_div_pos.mpr ht)
      rwa [e,show a/T/(1/T) = a by field_simp,
        show (1-b)/T/(1/T) = 1-b by field_simp,sub_sub_cancel] at hh
    refine ⟨i,r,h,k,T,hr,ht,rfl,chart_level hp hr ht hz.1 ?_ ?_⟩
    · exact aux r h _ ca
    · exact aux (1/r) k _ cb
  · exact False.elim ((not_lt_of_ge ho) hch.1)

theorem dual_admissible {p : Parameters} (hp : Admissible p) : Admissible (dual p) :=
  ⟨⟨hp.1.1,hp.1.2.1,one_div_pos.mpr hp.1.2.2⟩,div_pos hp.2 hp.1.2.2⟩

def reverseOrder (z : Config) := flipWeights (exchangeFeatures z)

theorem reverse_twice (z : Config) : reverseOrder (reverseOrder z) = z := by
  simp [reverseOrder,flipWeights,exchangeFeatures]

theorem reverse_rep {p : Parameters} (hp : Admissible p) {z : Config}
    (hz : Representative p z) : Representative (dual p) (reverseOrder z) := by
  have hn := winner_sign hp hz.1 hz.2.1
  have hw : z.w₂ < 0 := neg_of_mul_neg_right hn hz.2.2.le
  refine ⟨?_,?_,neg_pos.mpr hw⟩
  · intro y
    have e := hz.1 (exchangeFeatures y)
    rw [loss_exchange p hp.1 z,loss_exchange p hp.1 (exchangeFeatures y),exchange_twice] at e
    unfold reverseOrder
    rw [loss_flip]
    exact le_of_mul_le_mul_left e hp.1.2.2
  · simpa [Axis,reverseOrder,flipWeights,exchangeFeatures,mul_comm] using hz.2.1

#print axioms rowVariance
#print axioms offset
#print axioms affineA
#print axioms affineB
#print axioms commonA
#print axioms commonB
#print axioms chartA
#print axioms chartB
#print axioms chart_formula
#print axioms row_truncated
#print axioms chart_values
#print axioms chart_bias_transfer
#print axioms chartE
#print axioms chart_deriv
#print axioms bias_zero
#print axioms winner_bias_minima
#print axioms affine_centered
#print axioms normalized_code
#print axioms StationaryLevel
#print axioms chart_level
#print axioms chart_level_complex
#print axioms ordered_level
#print axioms dual_admissible
#print axioms reverseOrder
#print axioms reverse_twice
#print axioms reverse_rep

end
end MaisO51
