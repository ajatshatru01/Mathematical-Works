import MaisO51.Probability
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Scalar reduction, importance normalization and off-axis coordinates. -/
namespace MaisO51
open MeasureTheory
noncomputable section

def conditionalLoss (S a s : ℝ) : ℝ :=
  ∫ x, (x - relu (a * x + s)) ^ 2 ∂inputLaw S

def scalarLoss (S a r b : ℝ) : ℝ :=
  ∫ xy, (xy.1 - relu (a * xy.1 + r * xy.2 + b)) ^ 2 ∂jointLaw S

theorem scalar_condition {S : ℝ} (h0 : 0 < S) (h1 : S < 1) (a r b : ℝ) :
    scalarLoss S a r b = ∫ y, conditionalLoss S a (b + r * y) ∂inputLaw S := by
  unfold scalarLoss conditionalLoss
  rw [joint_condition_second h0 h1 (by unfold relu; fun_prop)]
  simp_rw [add_assoc, add_comm b]

theorem second_scalar {S : ℝ} (h0 : 0 < S) (h1 : S < 1) (z : Config) :
    (∫ xy, secondError z xy ∂jointLaw S) =
      scalarLoss S (z.w₂ ^ 2) (z.w₁ * z.w₂) z.b₂ := by
  rw [joint_condition_first h0 h1 (secondError_continuous z), scalar_condition h0 h1]
  unfold secondError conditionalLoss
  simp only [add_comm (z.w₁ * z.w₂ * _) (z.w₂ ^ 2 * _), add_assoc, add_comm z.b₂]

theorem loss_scalar (p : Parameters) (h0 : 0 < p.S) (h1 : p.S < 1) (z : Config) :
    loss p z =
      scalarLoss p.S (z.w₁ ^ 2) (z.w₁ * z.w₂) z.b₁ +
      p.I * scalarLoss p.S (z.w₂ ^ 2) (z.w₁ * z.w₂) z.b₂ +
      2 * p.lam * z.w₁ ^ 2 * z.w₂ ^ 2 := by
  have hF := joint_integrable h0 h1 (firstError_continuous z)
  have hG := joint_integrable h0 h1 (secondError_continuous z)
  unfold loss reconstruction
  rw [integral_add hF (hG.const_mul p.I), integral_const_mul, second_scalar h0 h1]
  rfl

theorem cross_square (z : Config) : (z.w₁ * z.w₂)^2 = z.w₁^2 * z.w₂^2 :=
  mul_pow _ _ _

theorem loss_penalty (p : Parameters) (z : Config) :
    loss p z = loss ⟨p.S, p.I, 0⟩ z + 2 * p.lam * (z.w₁ * z.w₂)^2 := by
  simp only [loss, penalty, cross_square]
  ring

theorem loss_flip (p : Parameters) (z : Config) : loss p (flipWeights z) = loss p z := by
  simp [loss, reconstruction, firstError, secondError, penalty, flipWeights]

theorem exchange_twice (z : Config) : exchangeFeatures (exchangeFeatures z) = z := rfl

theorem loss_exchange (p : Parameters) (hp : RayDomain p.S p.I) (z : Config) :
    loss p z = p.I * loss (dual p) (exchangeFeatures z) := by
  rw [loss_scalar p hp.1 hp.2.1, loss_scalar (dual p) hp.1 hp.2.1]
  simp only [dual, exchangeFeatures, mul_comm z.w₂ z.w₁]
  have hi := hp.2.2.ne'
  field_simp
  ring

theorem symmetry_target : SymmetryTarget :=
  fun p hp z => ⟨loss_flip p z, loss_exchange p hp.1 z⟩

def normalized (p : Parameters) : Parameters := if p.I ≤ 1 then p else dual p

def orderedConfig (I : ℝ) (z : Config) : Config :=
  if I ≤ 1 then z else exchangeFeatures z

theorem ordered_twice (I : ℝ) (z : Config) :
    orderedConfig I (orderedConfig I z) = z := by
  by_cases h : I ≤ 1 <;> simp [orderedConfig, h, exchange_twice]

theorem normalized_formula (p : Parameters) (hi : 0 < p.I) :
    normalized p = ⟨p.S, min p.I (1 / p.I), p.lam / max 1 p.I⟩ := by
  by_cases h : p.I ≤ 1
  · have h' : (1 : ℝ) ≤ 1 / p.I := (one_le_div hi).mpr h
    rw [normalized, if_pos h, min_eq_left (h.trans h'), max_eq_left h, div_one]
  · have h' := le_of_not_ge h
    have h'' : 1 / p.I ≤ 1 := (div_le_one hi).mpr h'
    rw [normalized, if_neg h, min_eq_right (h''.trans h'), max_eq_right h']
    rfl

theorem normalized_domain (p : Parameters) (hp : Admissible p) :
    Admissible (normalized p) ∧ (normalized p).I ≤ 1 := by
  unfold normalized
  split
  · exact ⟨hp, by assumption⟩
  · rename_i h
    have hi := hp.1.2.2
    exact ⟨⟨⟨hp.1.1, hp.1.2.1, div_pos one_pos hi⟩, div_pos hp.2 hi⟩,
      (div_le_one hi).mpr (le_of_not_ge h)⟩

theorem loss_normalized (p : Parameters) (hp : RayDomain p.S p.I) (z : Config) :
    loss p z = max 1 p.I * loss (normalized p) (orderedConfig p.I z) := by
  by_cases h : p.I ≤ 1
  · simp [normalized, orderedConfig, h, max_eq_left h]
  · simp only [normalized, orderedConfig, if_neg h, max_eq_right (le_of_not_ge h)]
    exact loss_exchange p hp z

theorem axisValue_normalized (p : Parameters) (hi : 0 < p.I) :
    axisValue p.S p.I = max 1 p.I * axisValue (normalized p).S (normalized p).I := by
  by_cases h : p.I ≤ 1
  · simp [normalized, h, max_eq_left h]
  · have h' : 1 ≤ p.I := le_of_not_ge h
    simp only [normalized, if_neg h, dual, axisValue, min_eq_left h', max_eq_right h',
      min_eq_right ((div_le_one hi).mpr h')]
    have hn := hi.ne'
    field_simp

theorem winner_normalized (p : Parameters) (hp : RayDomain p.S p.I) (z : Config) :
    Winner p z ↔ Winner (normalized p) (orderedConfig p.I z) := by
  have hm : 0 < max 1 p.I := lt_of_lt_of_le one_pos (le_max_left _ _)
  constructor
  · intro hz y
    have h := hz (orderedConfig p.I y)
    rw [loss_normalized p hp z, loss_normalized p hp (orderedConfig p.I y),
      ordered_twice] at h
    exact le_of_mul_le_mul_left h hm
  · intro hz y
    rw [loss_normalized p hp z, loss_normalized p hp y]
    exact mul_le_mul_of_nonneg_left (hz _) hm.le

theorem minimum_normalized (p : Parameters) (hp : RayDomain p.S p.I) (m : ℝ) :
    MinimumAt p (max 1 p.I * m) ↔ MinimumAt (normalized p) m := by
  have hm : 0 < max 1 p.I := lt_of_lt_of_le one_pos (le_max_left _ _)
  constructor
  · rintro ⟨z, hz, he⟩
    rw [loss_normalized p hp] at he
    exact ⟨_, (winner_normalized p hp z).mp hz, mul_left_cancel₀ hm.ne' he⟩
  · rintro ⟨z, hz, he⟩
    refine ⟨orderedConfig p.I z, ?_, ?_⟩
    · rw [winner_normalized p hp, ordered_twice]
      exact hz
    · rw [loss_normalized p hp, ordered_twice, he]

/-- The signed coordinates are valid on two open sheets in (a,t,b₁,b₂). -/
structure SignedPoint where
  σ : ℝ
  a : ℝ
  t : ℝ
  b₁ : ℝ
  b₂ : ℝ

def ChartValid (x : SignedPoint) : Prop :=
  (x.σ = -1 ∨ x.σ = 1) ∧ 0 < x.a ∧ 0 < x.t

def chartMap (x : SignedPoint) : Config :=
  ⟨Real.sqrt x.a, x.σ * x.t / Real.sqrt x.a, x.b₁, x.b₂⟩

def chartCoords (z : Config) : SignedPoint :=
  ⟨if z.w₁ * z.w₂ < 0 then -1 else 1, z.w₁ ^ 2, |z.w₁ * z.w₂|, z.b₁, z.b₂⟩

theorem chart_valid_iff (z : Config) : ChartValid (chartCoords z) ↔ ¬ Axis z := by
  unfold ChartValid chartCoords Axis
  simp only [abs_pos]
  constructor
  · exact fun h => h.2.2
  · intro h
    have hw : z.w₁ ≠ 0 := left_ne_zero_of_mul h
    exact ⟨by split <;> simp, sq_pos_of_ne_zero hw, h⟩

theorem chart_cross (x : SignedPoint) (hx : ChartValid x) :
    (chartMap x).w₁ * (chartMap x).w₂ = x.σ * x.t := by
  have hn := (Real.sqrt_pos.2 hx.2.1).ne'
  simp only [chartMap]
  field_simp

theorem chart_signals (x : SignedPoint) (hx : ChartValid x) :
    (chartMap x).w₁ ^ 2 = x.a ∧ (chartMap x).w₂ ^ 2 = x.t ^ 2 / x.a := by
  have hs : x.σ ^ 2 = 1 := by rcases hx.1 with h | h <;> norm_num [h]
  simp only [chartMap, div_pow, mul_pow, Real.sq_sqrt hx.2.1.le, hs, one_mul, and_self]

theorem coords_after_map (x : SignedPoint) (hx : ChartValid x) :
    chartCoords (chartMap x) = x := by
  have ht := hx.2.2
  have habs : |x.σ * x.t| = x.t := by
    rcases hx.1 with h | h <;> simp [h, abs_of_pos ht]
  have hs : (if x.σ * x.t < 0 then (-1 : ℝ) else 1) = x.σ := by
    rcases hx.1 with h | h <;> simp [h, ht, not_lt.mpr ht.le]
  unfold chartCoords
  rw [chart_cross x hx, (chart_signals x hx).1, hs, habs]
  rfl

theorem chart_range (x : SignedPoint) (hx : ChartValid x) :
    ¬ Axis (chartMap x) ∧ 0 < (chartMap x).w₁ := by
  refine ⟨(chart_valid_iff _).mp ?_, Real.sqrt_pos.2 hx.2.1⟩
  rwa [coords_after_map x hx]

theorem coords_flip (z : Config) : chartCoords (flipWeights z) = chartCoords z := by
  simp [chartCoords, flipWeights]

theorem map_after_coords (z : Config) (hw : 0 < z.w₁) :
    chartMap (chartCoords z) = z := by
  have hr : (chartCoords z).σ * (chartCoords z).t = z.w₁ * z.w₂ := by
    simp only [chartCoords]
    split
    · rename_i h
      rw [abs_of_neg h, neg_one_mul, neg_neg]
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h), one_mul]
  unfold chartMap
  rw [hr]
  simp [chartCoords, Real.sqrt_sq hw.le, mul_div_cancel_left₀ _ hw.ne']

theorem chart_orbit (z : Config) (hz : ¬ Axis z) :
    SameOrbit (chartMap (chartCoords z)) z := by
  have hw : z.w₁ ≠ 0 := left_ne_zero_of_mul hz
  rcases lt_or_gt_of_ne hw with h | h
  · have hp : 0 < (flipWeights z).w₁ := neg_pos.mpr h
    right
    rw [← coords_flip z, map_after_coords _ hp]
    simp [flipWeights]
  · exact Or.inl (map_after_coords z h).symm

theorem chart_unique (x : SignedPoint) (hx : ChartValid x) (z : Config) :
    SameOrbit (chartMap x) z ↔ chartCoords z = x := by
  constructor
  · rintro (rfl | rfl)
    · exact coords_after_map x hx
    · rw [coords_flip, coords_after_map x hx]
  · intro he
    have hz := (chart_valid_iff z).mp (he.symm ▸ hx)
    rw [← he]
    exact chart_orbit z hz

theorem chart_loss (p : Parameters) (hp : RayDomain p.S p.I) (x : SignedPoint) (hx : ChartValid x) :
    loss p (chartMap x) =
      scalarLoss p.S x.a (x.σ * x.t) x.b₁ +
      p.I * scalarLoss p.S (x.t ^ 2 / x.a) (x.σ * x.t) x.b₂ + 2 * p.lam * x.t ^ 2 := by
  rw [loss_scalar p hp.1 hp.2.1, chart_cross x hx, (chart_signals x hx).1,
    (chart_signals x hx).2]
  have ha := hx.2.1.ne'
  congr 1
  field_simp
  ring

theorem penalty_normalized (p : Parameters) (hi : 0 < p.I) (z : Config) :
    penalty p.lam z =
      max 1 p.I * penalty (p.lam / max 1 p.I) (orderedConfig p.I z) := by
  by_cases h : p.I ≤ 1
  · simp [orderedConfig, h, max_eq_left h]
  · have hn := hi.ne'
    simp only [orderedConfig, if_neg h, max_eq_right (le_of_not_ge h), penalty, exchangeFeatures]
    field_simp
    ring

theorem ordered_axis (I : ℝ) (z : Config) : Axis (orderedConfig I z) ↔ Axis z := by
  by_cases h : I ≤ 1 <;> simp [orderedConfig, h, exchangeFeatures, Axis, mul_comm z.w₂ z.w₁]

/-- On a fixed sign sheet, t is a polynomial in the two physical weights. -/
def sheetInverse (σ : ℝ) (w : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (w.1 ^ 2, σ * (w.1 * w.2.1), w.2.2.1, w.2.2.2)

theorem sheetInverse_chart (x : SignedPoint) (hx : ChartValid x) :
    sheetInverse x.σ (coords (chartMap x)) = (x.a, x.t, x.b₁, x.b₂) := by
  unfold sheetInverse coords
  simp only [(chart_signals x hx).1, chart_cross x hx]
  have he : x.σ * (x.σ * x.t) = x.t := by
    rcases hx.1 with h | h <;> simp [h]
  rw [he]
  rfl

open scoped ContDiff

theorem sheetInverse_smooth (σ : ℝ) : ContDiff ℝ ∞ (sheetInverse σ) := by
  have h : ContDiff ℝ ∞ (id : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ) := contDiff_id
  have ht := (contDiff_const (c := σ)).mul (h.fst.mul h.snd.fst)
  exact (h.fst.pow 2).prodMk (ht.prodMk h.snd.snd)

theorem chart_smooth (σ : ℝ) (u : ℝ × ℝ × ℝ × ℝ) (hu : 0 < u.1) :
    ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ × ℝ =>
      coords (chartMap ⟨σ, v.1, v.2.1, v.2.2.1, v.2.2.2⟩)) u := by
  have h : ContDiffAt ℝ ∞ id u := contDiffAt_id
  have hr := h.fst.sqrt hu.ne'
  have ht := (contDiffAt_const (c := σ)).mul h.snd.fst
  exact hr.prodMk ((ht.div hr (Real.sqrt_pos.mpr hu).ne').prodMk h.snd.snd)

#print axioms conditionalLoss
#print axioms scalarLoss
#print axioms scalar_condition
#print axioms second_scalar
#print axioms loss_scalar
#print axioms cross_square
#print axioms loss_penalty
#print axioms loss_flip
#print axioms exchange_twice
#print axioms loss_exchange
#print axioms symmetry_target
#print axioms normalized
#print axioms orderedConfig
#print axioms ordered_twice
#print axioms normalized_formula
#print axioms normalized_domain
#print axioms loss_normalized
#print axioms axisValue_normalized
#print axioms winner_normalized
#print axioms minimum_normalized
#print axioms SignedPoint
#print axioms ChartValid
#print axioms chartMap
#print axioms chartCoords
#print axioms chart_valid_iff
#print axioms chart_cross
#print axioms chart_signals
#print axioms coords_after_map
#print axioms chart_range
#print axioms coords_flip
#print axioms map_after_coords
#print axioms chart_orbit
#print axioms chart_unique
#print axioms chart_loss
#print axioms penalty_normalized
#print axioms ordered_axis
#print axioms sheetInverse
#print axioms sheetInverse_chart
#print axioms sheetInverse_smooth
#print axioms chart_smooth

end
end MaisO51
