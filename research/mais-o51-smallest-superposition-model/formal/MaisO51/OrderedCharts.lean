import MaisO51.WeightSlope
import MaisO51.LiveBias

/-! Physical label order and the half-open chart convention. -/
namespace MaisO51
noncomputable section

variable {p : Parameters} {z : Config} {S a c t b d : ℝ}

theorem winner_bias_positive (hp : Admissible p) (hw : Winner p z) (hz : ¬ Axis z) :
    0 < z.b₁ ∧ 0 < z.b₂ ∧ (|z.w₁| = |z.w₂| → z.b₁ = z.b₂ ∧ p.I = 1) := by
  have ht := neg_pos.mpr (winner_sign hp hw hz)
  obtain ⟨u,v,e⟩ := winner_rows hp hw ht (neg_neg _).symm
  refine ⟨u.2.2.2,v.2.2.2,?_⟩
  intro h
  have eq : z.w₁^2 = z.w₂^2 := by rw [← sq_abs,h,sq_abs]
  rw [← eq] at v e
  have hb := balance_unique hp.1.1 hp.1.2.1 u.1.1 ht u.1.2.1 v.1.2.1 u.1.2.2.1 v.1.2.2.1
  rw [← hb] at e
  refine ⟨hb,?_⟩
  apply mul_right_cancel₀ (mul_neg_of_pos_of_neg u.1.1 u.2.2.1).ne
  rw [one_mul]
  exact e.symm

theorem winner_swap_order (hp : Admissible p) (hw : Winner p z) :
    (p.I-1)*(scalarLoss p.S (z.w₂^2) (z.w₁*z.w₂) z.b₂ -
      scalarLoss p.S (z.w₁^2) (z.w₁*z.w₂) z.b₁) ≤ 0 := by
  have h := hw (exchangeFeatures z)
  simp only [loss_scalar p hp.1.1 hp.1.2.1,exchangeFeatures,mul_comm z.w₂ z.w₁] at h
  linarith only [h]

theorem strong_below (h0 : 0 < S) (h1 : S < 1) (ht : 0 < t)
    (u : WinningRow S a t b) (v : WinningRow S c t d)
    (hac : c ≤ a) (he : t^2 = a*c)
    (budget : scalarLoss S a (-t) b + scalarLoss S c (-t) d < vVal S) : b < t := by
  by_contra! h
  have hc : t ≤ affineCenter S a t :=
    (affine_iff h0 h1 u.1.1 ht u.1.2.1 u.1.2.2.1).mp h
  have hd : t ≤ d := by
    apply (affine_iff h0 h1 v.1.1 ht v.1.2.1 v.1.2.2.1).mpr
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith : 1-a+t ≤ 1-c+t)
      (show 0 ≤ muVal S from (half_pos (sub_pos.mpr h1)).le))
  rw [affine_floor h0 h1 u.1.1 ht h u.1.2.2.1,affine_floor h0 h1 v.1.1 ht hd v.1.2.2.1,
    ← add_mul,he,show (1-a)^2+a*c+((1-c)^2+a*c) = 1+(a+c-1)^2 by ring,
    add_mul,one_mul] at budget
  linarith only [budget,mul_nonneg (sq_nonneg (a+c-1)) (vVal_bounds h0 h1).1.le]

inductive WeakKind
  | mixed
  | common
  | affine
  deriving DecidableEq

def chartIndices : List (Bool × WeakKind) :=
  [(false,.mixed),(false,.common),(false,.affine),
   (true,.mixed),(true,.common),(true,.affine)]

theorem six_indices : chartIndices.length = 6 ∧ chartIndices.Nodup ∧
    ∀ i, i ∈ chartIndices := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨j,k⟩
  cases j <;> cases k <;> decide

def weakKind (c t d : ℝ) : WeakKind :=
  if d < t-c then .mixed else if d < t then .common else .affine

def rowCode (a t b : ℝ) : CornerCode :=
  ⟨decide (0 ≤ b),decide (0 ≤ b+a),decide (0 ≤ b+ -t),decide (0 ≤ b+a+ -t)⟩

def weakCode : WeakKind → CornerCode
  | .mixed => ⟨true,true,false,false⟩
  | .common => ⟨true,true,false,true⟩
  | .affine => ⟨true,true,true,true⟩

def ChartRows (S a c t b d : ℝ) (k : WeakKind) : Prop :=
  0 < c ∧ c ≤ t ∧ t ≤ a ∧ t^2 = a*c ∧ 0 < b ∧ b < t ∧ 0 < d ∧
  rowCode a t b = weakCode .common ∧ rowCode c t d = weakCode k ∧
  k = weakKind c t d ∧ (t ≤ d → d = affineCenter S c t)

def InOrderedChart (p : Parameters) (z : Config) (i : Bool × WeakKind) : Prop :=
  let t := -(z.w₁*z.w₂)
  if i.1 then z.w₁^2 < z.w₂^2 ∧ ChartRows p.S (z.w₂^2) (z.w₁^2) t z.b₂ z.b₁ i.2
  else z.w₂^2 ≤ z.w₁^2 ∧ ChartRows p.S (z.w₁^2) (z.w₂^2) t z.b₁ z.b₂ i.2

theorem weak_code_exact (hc : 0 < c) (hd : 0 < d) :
    rowCode c t d = weakCode (weakKind c t d) := by
  unfold rowCode weakKind
  split_ifs <;> simp [weakCode,hd.le,show 0 ≤ d+c by positivity] <;>
    constructor <;> linarith

theorem chart_rows (h0 : 0 < S) (h1 : S < 1) (ht : 0 < t)
    (u : WinningRow S a t b) (v : WinningRow S c t d)
    (hac : c ≤ a) (he : t^2 = a*c)
    (budget : scalarLoss S a (-t) b + scalarLoss S c (-t) d < vVal S) :
    ChartRows S a c t b d (weakKind c t d) := by
  have ha := u.1.1
  have hc := v.1.1
  have hb := u.2.2.2
  have hd := v.2.2.2
  have hct : c ≤ t := by nlinarith
  have hta : t ≤ a := by nlinarith
  have hbt := strong_below h0 h1 ht u v hac he budget
  refine ⟨hc,hct,hta,he,hb,hbt,hd,?_,weak_code_exact hc hd,rfl,?_⟩
  · simp [rowCode,weakCode,hb.le,show 0 ≤ b+a by positivity,
      hbt,show 0 ≤ b+a+ -t by linarith]
  · exact fun h => (affine_balance h0 h1 hc ht h).mp v.1.2.2.1

theorem canonical_chart (hp : Admissible p) (hw : Winner p z) (hz : ¬ Axis z) :
    ∃! i, i ∈ chartIndices ∧ InOrderedChart p z i := by
  have ht := neg_pos.mpr (winner_sign hp hw hz)
  obtain ⟨u,v,_⟩ := winner_rows hp hw ht (neg_neg _).symm
  have budget := off_axis_budget hp hz (winner_sublevel hp hw)
  have he : (-(z.w₁*z.w₂))^2 = z.w₁^2*z.w₂^2 := by rw [neg_sq,cross_square]
  rcases lt_or_ge (z.w₁^2) (z.w₂^2) with h | h
  · have r := chart_rows hp.1.1 hp.1.2.1 ht v u h.le (he.trans (mul_comm _ _))
      (by rw [neg_neg,add_comm]; exact budget)
    refine ⟨(true,_),⟨six_indices.2.2 _,h,r⟩,?_⟩
    rintro ⟨j,k⟩ ⟨_,hj⟩
    cases j
    · exact False.elim ((not_le.mpr h) hj.1)
    · exact Prod.ext rfl hj.2.2.2.2.2.2.2.2.2.2.1
  · have r := chart_rows hp.1.1 hp.1.2.1 ht u v h he (by rw [neg_neg]; exact budget)
    refine ⟨(false,_),⟨six_indices.2.2 _,h,r⟩,?_⟩
    rintro ⟨j,k⟩ ⟨_,hj⟩
    cases j
    · exact Prod.ext rfl hj.2.2.2.2.2.2.2.2.2.2.1
    · exact False.elim ((not_lt.mpr h) hj.1)

theorem chart_seams (hc : 0 < c) (t : ℝ) :
    weakKind c t (t-c) = .common ∧ weakKind c t t = .affine ∧
    ∀ d : ℝ, 0 < d → weakKind t t d ≠ .mixed := by
  refine ⟨by simp [weakKind,hc],by simp [weakKind,hc.le],?_⟩
  intro d hd
  simp only [weakKind,sub_self,if_neg (not_lt.mpr hd.le)]
  split <;> decide

theorem physical_codes (z : Config) :
    rowCode (z.w₁^2) (-(z.w₁*z.w₂)) z.b₁ =
      ⟨activeCorner z false 0,activeCorner z false 1,activeCorner z false 2,activeCorner z false 3⟩ ∧
    rowCode (z.w₂^2) (-(z.w₁*z.w₂)) z.b₂ =
      ⟨activeCorner z true 0,activeCorner z true 1,activeCorner z true 2,activeCorner z true 3⟩ := by
  simp only [rowCode,neg_neg]
  exact ⟨rfl,rfl⟩

#print axioms winner_bias_positive
#print axioms winner_swap_order
#print axioms strong_below
#print axioms WeakKind
#print axioms chartIndices
#print axioms six_indices
#print axioms weakKind
#print axioms rowCode
#print axioms weakCode
#print axioms ChartRows
#print axioms InOrderedChart
#print axioms weak_code_exact
#print axioms chart_rows
#print axioms canonical_chart
#print axioms chart_seams
#print axioms physical_codes

end
end MaisO51
