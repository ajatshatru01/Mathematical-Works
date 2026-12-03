import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAIS-O51: Core Verified Algebraic Inequalities and Witness Bounds

Kept strictly inside `research/mais-o51-smallest-superposition-model/formal/`.
See `source_correspondence.md` for line-by-line mapping to the analytical proofs.
-/

namespace MaisO51

/-- Distribution mean `mu = (1 - S) / 2` and variance `v = q / 3 - (q / 2)^2`. -/
noncomputable def qVal (S : ℝ) : ℝ := 1 - S
noncomputable def muVal (S : ℝ) : ℝ := qVal S / 2
noncomputable def vVal (S : ℝ) : ℝ := qVal S / 3 - (muVal S) ^ 2

theorem vVal_identities (S : ℝ) :
    vVal S = qVal S * S / 3 + (qVal S) ^ 2 / 12 ∧
    vVal S = qVal S * (4 - 3 * qVal S) / 12 := by
  unfold vVal muVal qVal
  constructor <;> ring

theorem vVal_bounds {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    0 < vVal S ∧ vVal S < qVal S / 3 := by
  have hq0 : 0 < qVal S := by unfold qVal; linarith
  have hq1 : qVal S < 1 := by unfold qVal; linarith
  rw [(vVal_identities S).2]
  constructor
  · have h4 : 0 < 4 - 3 * qVal S := by linarith
    positivity
  · have hq_sq : 0 < (qVal S) ^ 2 := sq_pos_of_pos hq0
    have h_eq : qVal S * (4 - 3 * qVal S) / 12 = qVal S / 3 - (qVal S) ^ 2 / 4 := by ring
    linarith

/-- Coercivity helper: for `a > 1` and `x0 ∈ [0, 1]`,
    `x0^3 / 3 + (a - 1)^2 * (1 - x0)^3 / 12 ≥ (a - 1)^2 / (3 * (a + 1)^2)`. -/
theorem coercivity_edge_bound {a x0 : ℝ} (ha : 1 < a) (hx0 : 0 ≤ x0) (hx1 : x0 ≤ 1) :
    (a - 1) ^ 2 / (3 * (a + 1) ^ 2) ≤ x0 ^ 3 / 3 + (a - 1) ^ 2 * (1 - x0) ^ 3 / 12 := by
  have ha1 : 0 < a + 1 := by linarith
  have ha_pos : 0 < a - 1 := by linarith
  set y : ℝ := (a + 1) * x0 - (a - 1)
  have hy_lo : -(a - 1) ≤ y := by
    dsimp [y]
    have : 0 ≤ (a + 1) * x0 := mul_nonneg ha1.le hx0
    linarith
  have hy_hi : y ≤ 2 := by
    dsimp [y]
    have : (a + 1) * x0 ≤ a + 1 := by
      calc (a + 1) * x0 ≤ (a + 1) * 1 := mul_le_mul_of_nonneg_left hx1 ha1.le
        _ = a + 1 := mul_one _
    linarith
  have h_ident :
      4 * (a + 1) ^ 3 * x0 ^ 3 + (a - 1) ^ 2 * (a + 1) ^ 3 * (1 - x0) ^ 3 - 4 * (a - 1) ^ 2 * (a + 1) =
        y ^ 2 * (6 * (a ^ 2 - 1) + (4 - (a - 1) ^ 2) * y) := by
    dsimp [y]
    ring
  have h_nonneg_factor : 0 ≤ 6 * (a ^ 2 - 1) + (4 - (a - 1) ^ 2) * y := by
    by_cases hy0 : 0 ≤ y
    · have h1 : -(a - 1) ^ 2 * 2 ≤ -(a - 1) ^ 2 * y := by
        have : (a - 1) ^ 2 * y ≤ (a - 1) ^ 2 * 2 := mul_le_mul_of_nonneg_left hy_hi (sq_nonneg _)
        linarith
      have h2 : -(a - 1) ^ 2 * y ≤ (4 - (a - 1) ^ 2) * y := by
        have : 0 ≤ 4 * y := by linarith
        linarith
      have h3 : 6 * (a ^ 2 - 1) - (a - 1) ^ 2 * 2 = 4 * (a - 1) * (a + 2) := by ring
      have h4 : 0 ≤ 4 * (a - 1) * (a + 2) := by positivity
      linarith
    · have hy_neg : y ≤ 0 := le_of_not_ge hy0
      by_cases h4 : 0 ≤ 4 - (a - 1) ^ 2
      · have h1 : (4 - (a - 1) ^ 2) * (-(a - 1)) ≤ (4 - (a - 1) ^ 2) * y :=
          mul_le_mul_of_nonneg_left hy_lo h4
        have h2 : 6 * (a ^ 2 - 1) + (4 - (a - 1) ^ 2) * (-(a - 1)) = (a - 1) * (a ^ 2 + 4 * a + 3) := by
          ring
        have h3 : 0 ≤ (a - 1) * (a ^ 2 + 4 * a + 3) := by positivity
        linarith
      · have h4_neg : 4 - (a - 1) ^ 2 ≤ 0 := le_of_not_ge h4
        have h1 : 0 ≤ (4 - (a - 1) ^ 2) * y := mul_nonneg_of_nonpos_of_nonpos h4_neg hy_neg
        have h2 : 0 ≤ 6 * (a ^ 2 - 1) := by
          have : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
          rw [this]; positivity
        linarith
  have h_prod : 0 ≤ y ^ 2 * (6 * (a ^ 2 - 1) + (4 - (a - 1) ^ 2) * y) :=
    mul_nonneg (sq_nonneg y) h_nonneg_factor
  have h_num : 4 * (a - 1) ^ 2 * (a + 1) ≤
      4 * (a + 1) ^ 3 * x0 ^ 3 + (a - 1) ^ 2 * (a + 1) ^ 3 * (1 - x0) ^ 3 := by
    linarith [h_ident]
  rw [div_le_iff₀ (show 0 < 3 * (a + 1) ^ 2 by positivity)]
  have h_eq : (x0 ^ 3 / 3 + (a - 1) ^ 2 * (1 - x0) ^ 3 / 12) * (3 * (a + 1) ^ 2) =
      (4 * (a + 1) ^ 3 * x0 ^ 3 + (a - 1) ^ 2 * (a + 1) ^ 3 * (1 - x0) ^ 3) / (4 * (a + 1)) := by
    field_simp
    ring
  rw [h_eq, le_div_iff₀ (show 0 < 4 * (a + 1) by positivity)]
  linarith [h_num, show (a - 1) ^ 2 * (4 * (a + 1)) = 4 * (a - 1) ^ 2 * (a + 1) by ring]

/-- Universal lower bound for `++++` + `++++`:
    for `0 < I ≤ 1` and `a, c ≥ 0`, `(1 - a)^2 + I * (1 - c)^2 + (1 + I) * a * c ≥ I`. -/
theorem quad_linear_lower_bound {I a c : ℝ} (hI0 : 0 < I) (hI1 : I ≤ 1) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    I ≤ (1 - a) ^ 2 + I * (1 - c) ^ 2 + (1 + I) * a * c := by
  by_cases hcase : (1 + I) * c ≤ 2
  · have h_comp :
        (1 - a) ^ 2 + I * (1 - c) ^ 2 + (1 + I) * a * c - I =
          (a - (1 - (1 + I) * c / 2)) ^ 2 + (1 - I) * c * (1 - (1 - I) * c / 4) := by
      ring
    have h1 : 0 ≤ (1 - I) * c := mul_nonneg (by linarith) hc
    have h2 : (1 - I) * c ≤ (1 + I) * c := by
      have : 0 ≤ 2 * I * c := by positivity
      linarith
    have h3 : 0 ≤ 1 - (1 - I) * c / 4 := by linarith
    have h4 : 0 ≤ (a - (1 - (1 + I) * c / 2)) ^ 2 := sq_nonneg _
    have h5 : 0 ≤ (1 - I) * c * (1 - (1 - I) * c / 4) := mul_nonneg h1 h3
    linarith
  · have hc_gt : 2 < (1 + I) * c := lt_of_not_ge hcase
    have h_ident :
        (1 - a) ^ 2 + I * (1 - c) ^ 2 + (1 + I) * a * c - I =
          a ^ 2 + a * ((1 + I) * c - 2) + (1 - I) + I * (1 - c) ^ 2 := by
      ring
    have h_pos1 : 0 ≤ a ^ 2 := sq_nonneg a
    have h_pos2 : 0 ≤ a * ((1 + I) * c - 2) := mul_nonneg ha (by linarith)
    have h_pos3 : 0 ≤ 1 - I := by linarith
    have h_pos4 : 0 ≤ I * (1 - c) ^ 2 := mul_nonneg hI0.le (sq_nonneg (1 - c))
    linarith

/-- Universal bias positivity at `b = 0` for `++--` (`0 < α ≤ 1`, `β > 0`). -/
theorem bias_pos_deriv_ppmm {S α β : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) :
    0 < 3 * S * (1 - S) * (1 - α) * β + (1 - S) ^ 2 * α * (2 - α) := by
  have h1 : 0 ≤ 3 * S * (1 - S) * (1 - α) * β := by
    have : 0 ≤ 1 - α := by linarith
    have : 0 < 1 - S := by linarith
    positivity
  have h2 : 0 < (1 - S) ^ 2 * α * (2 - α) := by
    have : 0 < 1 - S := by linarith
    have : 0 < 2 - α := by linarith
    positivity
  linarith

/-- Universal bias positivity at `b = 0` for `++-+` (`0 < β ≤ α ≤ 1`). -/
theorem bias_pos_deriv_ppmp {S α β : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hβ0 : 0 < β) (hβα : β ≤ α) (hα1 : α ≤ 1) :
    α - 1 - (1 - S) * β + (1 - S) * (α + 1) * β ^ 2 / (3 * α ^ 2) < 0 := by
  have hα0 : 0 < α := lt_of_lt_of_le hβ0 hβα
  have hq0 : 0 < 1 - S := by linarith
  have h_eq :
      α - 1 - (1 - S) * β + (1 - S) * (α + 1) * β ^ 2 / (3 * α ^ 2) =
        (3 * α ^ 2 * (α - 1) + (1 - S) * β * ((α + 1) * β - 3 * α ^ 2)) / (3 * α ^ 2) := by
    field_simp
    ring
  rw [h_eq]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h_term1 : 3 * α ^ 2 * (α - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  by_cases hαhalf : (1 : ℝ) / 2 ≤ α
  · have h_lin : (α + 1) * β - 3 * α ^ 2 ≤ α * (1 - 2 * α) := by
      have h_le : (α + 1) * β ≤ (α + 1) * α := mul_le_mul_of_nonneg_left hβα (by linarith)
      linarith [show (α + 1) * α - 3 * α ^ 2 = α * (1 - 2 * α) by ring]
    have h_term2_nonpos : (1 - S) * β * ((α + 1) * β - 3 * α ^ 2) ≤ 0 := by
      have h_mul : α * (1 - 2 * α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0.le (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hq0 hβ0).le (le_trans h_lin h_mul)
    by_cases h1 : α = 1
    · subst h1
      have h_neg : (1 + 1 : ℝ) * β - 3 * 1 ^ 2 < 0 := by linarith
      have h_term2_neg : (1 - S) * β * ((1 + 1 : ℝ) * β - 3 * 1 ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hq0 hβ0) h_neg
      linarith
    · have hα_lt : α < 1 := lt_of_le_of_ne hα1 h1
      have h_term1_neg : 3 * α ^ 2 * (α - 1) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
  · have hα_lt : α < 1 / 2 := lt_of_not_ge hαhalf
    have h1 : (α + 1) * β ^ 2 ≤ (α + 1) * α * β := by
      have h_sq : β ^ 2 ≤ α * β := by
        calc β ^ 2 = β * β := sq β
          _ ≤ α * β := mul_le_mul_of_nonneg_right hβα hβ0.le
      have h_ap1 : 0 ≤ α + 1 := by linarith
      calc (α + 1) * β ^ 2 ≤ (α + 1) * (α * β) := mul_le_mul_of_nonneg_left h_sq h_ap1
        _ = (α + 1) * α * β := by ring
    have h2 : (1 - S) * β * ((α + 1) * β - 3 * α ^ 2) ≤ (1 - S) * (α ^ 2 * (1 - 2 * α)) := by
      have h_b1 : β * ((α + 1) * β - 3 * α ^ 2) ≤ α * ((α + 1) * α - 3 * α ^ 2) := by
        have : (α + 1) * β ^ 2 - 3 * α ^ 2 * β ≤ (α + 1) * α * β - 3 * α ^ 2 * β := by linarith
        have h_mid : (α + 1) * α * β - 3 * α ^ 2 * β = α * (1 - 2 * α) * β := by ring
        have h_rhs : α * (1 - 2 * α) * β ≤ α * (1 - 2 * α) * α := by
          have : 0 ≤ α * (1 - 2 * α) := mul_nonneg hα0.le (by linarith)
          exact mul_le_mul_of_nonneg_left hβα this
        linarith [show β * ((α + 1) * β - 3 * α ^ 2) = (α + 1) * β ^ 2 - 3 * α ^ 2 * β by ring,
                  show α * ((α + 1) * α - 3 * α ^ 2) = α * (1 - 2 * α) * α by ring]
      have : (1 - S) * (β * ((α + 1) * β - 3 * α ^ 2)) ≤ (1 - S) * (α * ((α + 1) * α - 3 * α ^ 2)) :=
        mul_le_mul_of_nonneg_left h_b1 hq0.le
      linarith [show (1 - S) * β * ((α + 1) * β - 3 * α ^ 2) = (1 - S) * (β * ((α + 1) * β - 3 * α ^ 2)) by ring,
                show α * ((α + 1) * α - 3 * α ^ 2) = α ^ 2 * (1 - 2 * α) by ring]
    have h3 : (1 - S) * (α ^ 2 * (1 - 2 * α)) < α ^ 2 * (1 - 2 * α) := by
      have h_pos : 0 < α ^ 2 * (1 - 2 * α) := mul_pos (sq_pos_of_pos hα0) (by linarith)
      have h_diff : 0 < (1 - (1 - S)) * (α ^ 2 * (1 - 2 * α)) := mul_pos (by linarith) h_pos
      linarith
    have h4 : 3 * α ^ 2 * (α - 1) + α ^ 2 * (1 - 2 * α) = α ^ 2 * (α - 2) := by ring
    have h5 : α ^ 2 * (α - 2) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hα0) (by linarith)
    linarith

/-- Stop-loss dominance algebraic core (`L5b`):
    for `0 < S < 1`, `q = 1 - S`, and `w ∈ [0, q]`, `q*(S + w)^3/3 > S*w^2 + q*w^3/3`. -/
theorem stop_loss_core {S w : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hw0 : 0 ≤ w) (hwq : w ≤ 1 - S) :
    S * w ^ 2 + (1 - S) * w ^ 3 / 3 < (1 - S) * (S + w) ^ 3 / 3 := by
  set q : ℝ := 1 - S
  have hq0 : 0 < q := by dsimp [q]; linarith
  have h_ident :
      q * (S + w) ^ 3 / 3 - (S * w ^ 2 + q * w ^ 3 / 3) =
        S ^ 2 * (q * S / 3 + w * (q - w)) := by
    dsimp [q]
    ring
  have h_pos1 : 0 < q * S / 3 := by positivity
  have h_pos2 : 0 ≤ w * (q - w) := mul_nonneg hw0 (by linarith)
  have h_pos : 0 < S ^ 2 * (q * S / 3 + w * (q - w)) := by positivity
  linarith

/-- Exact perturbation witness check at `S = 1/2, I = 1, lam = 1/100, t = 1/10`:
    the objective difference `L - vVal(1/2)` equals `-4741 / 30720000 < 0`. -/
theorem exact_witness_half :
    ((1 / 10 : ℝ) ^ 2 * (((1 / 2 : ℝ) * (1 / 6 - (1 / 4 : ℝ) ^ 2) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 3 / 3)) -
      1 * (5 / 48 : ℝ) + 2 * (1 / 100 : ℝ)) -
      (2 / 3 : ℝ) * (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ 3 * ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ 4 / 4) +
      1 * (5 / 48 : ℝ) * (1 / 10 : ℝ) ^ 4) = (-4741 / 30720000 : ℝ) ∧
    ((1 / 10 : ℝ) ^ 2 * (((1 / 2 : ℝ) * (1 / 6 - (1 / 4 : ℝ) ^ 2) +
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 3 / 3)) -
      1 * (5 / 48 : ℝ) + 2 * (1 / 100 : ℝ)) -
      (2 / 3 : ℝ) * (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ 3 * ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ 4 / 4) +
      1 * (5 / 48 : ℝ) * (1 / 10 : ℝ) ^ 4) < 0 := by
  constructor <;> norm_num

/-- Chamber `-+--` (`L6b`): stationarity wrt negative bias `bn` forces `(ap + 1) * w ∈ (2 * ap, 3 * ap)`. -/
theorem mpmm_stationarity_window {S ap bm w : ℝ}
    (hS0 : 0 < S) (hS1 : S < 1) (hap : 0 < ap) (hbm : 0 < bm) (hw : 0 < w)
    (hstat : 3 * S * bm * (2 * ap - (ap + 1) * w) + (1 - S) * w * (3 * ap - (ap + 1) * w) = 0) :
    2 * ap < (ap + 1) * w ∧ (ap + 1) * w < 3 * ap := by
  constructor
  · by_contra hle
    have h1 : 0 ≤ 3 * S * bm * (2 * ap - (ap + 1) * w) :=
      mul_nonneg (by positivity) (by linarith)
    have h2 : 0 < (1 - S) * w * (3 * ap - (ap + 1) * w) :=
      mul_pos (mul_pos (by linarith) hw) (by linarith)
    linarith
  · by_contra hle
    have hSpos : 0 < 3 * S * bm := mul_pos (mul_pos (by norm_num) hS0) hbm
    have hqpos : 0 < (1 - S) * w := mul_pos (by linarith) hw
    have h1 : 3 * S * bm * (2 * ap - (ap + 1) * w) < 0 := by nlinarith
    have h2 : (1 - S) * w * (3 * ap - (ap + 1) * w) ≤ 0 := by nlinarith
    linarith

/-- Chamber `-+--` (`L6b`): `w = ap - bn < ap` together with `2 * ap < (ap + 1) * w` forces `1 < ap`. -/
theorem mpmm_alpha_gt_one {ap w : ℝ} (hap : 0 < ap) (hw_lt : w < ap)
    (hwin : 2 * ap < (ap + 1) * w) : 1 < ap := by
  have h1 : (ap + 1) * w < (ap + 1) * ap := mul_lt_mul_of_pos_left hw_lt (by linarith)
  nlinarith

/-- Chamber `-+--` (`L6b`): strictly positive signs of `∂_β F_{-+--}` and the radial/bilinear Euler numerator. -/
theorem mpmm_deriv_signs {S ap w : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hap1 : 1 < ap) (hw : 0 < w)
    (hhigh : (ap + 1) * w < 3 * ap) :
    0 < w ^ 3 * (1 - S) ^ 2 * (4 * ap - (ap + 1) * w) ∧
    0 < S * w ^ 3 * (1 - S) * (ap - 1) * ((ap + 1) * w - 6 * ap) / ((ap + 1) * w - 3 * ap) := by
  have hq : 0 < 1 - S := by linarith
  constructor
  · have h4 : 0 < 4 * ap - (ap + 1) * w := by linarith
    positivity
  · rw [show ((ap + 1) * w - 6 * ap) = -(6 * ap - (ap + 1) * w) by ring,
        show ((ap + 1) * w - 3 * ap) = -(3 * ap - (ap + 1) * w) by ring,
        mul_neg, neg_div_neg_eq]
    have h6 : 0 < 6 * ap - (ap + 1) * w := by linarith
    have h3 : 0 < 3 * ap - (ap + 1) * w := by linarith
    have hapm : 0 < ap - 1 := by linarith
    positivity

/-- Chamber `-+-+` (`L6b`): algebraic gap `den_part - 2 * f1 > 0`. -/
theorem mpmp_den_gt_two_f1 {bm bn k : ℝ} (hbm : 0 < bm) (hbn : 0 ≤ bn) (hk : 0 ≤ k) :
    2 * ((bm + bn + k + 1) * (bm + k) - 2 * (bm + bn + k)) <
      (2 * bm ^ 2 + 2 * bm * bn + 5 * bm * k - bm + 3 * bn * k - 3 * bn + 3 * k ^ 2) := by
  have hid :
      (2 * bm ^ 2 + 2 * bm * bn + 5 * bm * k - bm + 3 * bn * k - 3 * bn + 3 * k ^ 2) -
        2 * ((bm + bn + k + 1) * (bm + k) - 2 * (bm + bn + k)) =
      (bm + bn + k) * (k + 1) + k := by ring
  have hpos : 0 < (bm + bn + k) * (k + 1) + k := by
    have h1 : 0 < (bm + bn + k) * (k + 1) := mul_pos (by linarith) (by linarith)
    linarith
  linarith

/-- Chamber `-+-+` (`L6b`): unified proof for all `bm + k < 2` that `f1 ≤ 0` forces `num_S < 0`. -/
theorem mpmp_f1_le_zero_numS_neg {bm bn k : ℝ} (hbm : 0 < bm) (hk : 0 ≤ k)
    (hm2 : bm + k < 2)
    (hf1 : (bm + bn + k + 1) * (bm + k) - 2 * (bm + bn + k) ≤ 0) :
    bm ^ 3 + bm ^ 2 * bn - 2 * bm ^ 2 - 3 * bm * bn + 3 * k ^ 3 +
      k ^ 2 * (6 * bm + 3 * bn - 3) + k * (4 * bm ^ 2 + 3 * bm * bn - 6 * bm - 6 * bn) < 0 := by
  set f1 := (bm + bn + k + 1) * (bm + k) - 2 * (bm + bn + k) with hf1_def
  set numS := bm ^ 3 + bm ^ 2 * bn - 2 * bm ^ 2 - 3 * bm * bn + 3 * k ^ 3 +
      k ^ 2 * (6 * bm + 3 * bn - 3) + k * (4 * bm ^ 2 + 3 * bm * bn - 6 * bm - 6 * bn) with hnum_def
  have hid : (2 - bm - k) * numS =
      -bm * (bm + 3 * k) + (bm * (2 - bm - k) + 2 * k * (2 - bm - k) + k * (2 - k) + bm) * f1 := by
    ring
  have hpos1 : 0 < bm * (bm + 3 * k) := mul_pos hbm (by linarith)
  have hpos2 : 0 ≤ bm * (2 - bm - k) + 2 * k * (2 - bm - k) + k * (2 - k) + bm := by
    have ha : 0 ≤ bm * (2 - bm - k) := mul_nonneg (by linarith) (by linarith)
    have hb : 0 ≤ 2 * k * (2 - bm - k) := mul_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ k * (2 - k) := mul_nonneg hk (by linarith)
    linarith
  have hf1_le' : f1 ≤ 0 := by rw [hf1_def]; exact hf1
  have hterm : (bm * (2 - bm - k) + 2 * k * (2 - bm - k) + k * (2 - k) + bm) * f1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpos2 hf1_le'
  have hprod : (2 - bm - k) * numS < 0 := by linarith
  by_contra hge
  have hnum_nn : 0 ≤ numS := not_lt.mp hge
  have hnn : 0 ≤ (2 - bm - k) * numS := mul_nonneg (by linarith) hnum_nn
  linarith

/-- Chamber `-+-+` (`L6b`): interior stationarity `S ∈ (0, 1)` forces `f1 > 0`, `den_part > 0`, `num_S < 0`, `cub_dbm < 0`, and `quart_op < 0`. -/
theorem mpmp_signs_pos {S bm bn k : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hbm : 0 < bm) (hbn : 0 ≤ bn) (hk : 0 ≤ k)
    (hstat : S * bm * (2 * bm ^ 2 + 2 * bm * bn + 5 * bm * k - bm + 3 * bn * k - 3 * bn + 3 * k ^ 2) +
      (bm ^ 3 + bm ^ 2 * bn - 2 * bm ^ 2 - 3 * bm * bn + 3 * k ^ 3 +
        k ^ 2 * (6 * bm + 3 * bn - 3) + k * (4 * bm ^ 2 + 3 * bm * bn - 6 * bm - 6 * bn)) = 0) :
    0 < (bm + bn + k + 1) * (bm + k) - 2 * (bm + bn + k) ∧
    0 < 2 * bm ^ 2 + 2 * bm * bn + 5 * bm * k - bm + 3 * bn * k - 3 * bn + 3 * k ^ 2 ∧
    bm ^ 3 + bm ^ 2 * bn - 2 * bm ^ 2 - 3 * bm * bn + 3 * k ^ 3 +
      k ^ 2 * (6 * bm + 3 * bn - 3) + k * (4 * bm ^ 2 + 3 * bm * bn - 6 * bm - 6 * bn) < 0 ∧
    bm ^ 3 + bm ^ 2 * bn + 5 * bm ^ 2 * k - 3 * bm ^ 2 + 4 * bm * bn * k - 4 * bm * bn +
      10 * bm * k ^ 2 - 12 * bm * k + 6 * bn * k ^ 2 - 12 * bn * k + 6 * k ^ 3 - 6 * k ^ 2 < 0 ∧
    bm ^ 4 + bm ^ 3 * bn + 6 * bm ^ 3 * k - 5 * bm ^ 3 + 5 * bm ^ 2 * bn * k - 6 * bm ^ 2 * bn +
      15 * bm ^ 2 * k ^ 2 - 25 * bm ^ 2 * k + 10 * bm * bn * k ^ 2 - 24 * bm * bn * k +
      16 * bm * k ^ 3 - 38 * bm * k ^ 2 + 6 * bn * k ^ 3 - 24 * bn * k ^ 2 + 6 * k ^ 4 - 18 * k ^ 3 < 0 := by
  set f1 := (bm + bn + k + 1) * (bm + k) - 2 * (bm + bn + k) with hf1_def
  set den_part := 2 * bm ^ 2 + 2 * bm * bn + 5 * bm * k - bm + 3 * bn * k - 3 * bn + 3 * k ^ 2 with hden_def
  set numS := bm ^ 3 + bm ^ 2 * bn - 2 * bm ^ 2 - 3 * bm * bn + 3 * k ^ 3 +
      k ^ 2 * (6 * bm + 3 * bn - 3) + k * (4 * bm ^ 2 + 3 * bm * bn - 6 * bm - 6 * bn) with hnum_def
  set cub := bm ^ 3 + bm ^ 2 * bn + 5 * bm ^ 2 * k - 3 * bm ^ 2 + 4 * bm * bn * k - 4 * bm * bn +
      10 * bm * k ^ 2 - 12 * bm * k + 6 * bn * k ^ 2 - 12 * bn * k + 6 * k ^ 3 - 6 * k ^ 2 with hcub_def
  set quart := bm ^ 4 + bm ^ 3 * bn + 6 * bm ^ 3 * k - 5 * bm ^ 3 + 5 * bm ^ 2 * bn * k - 6 * bm ^ 2 * bn +
      15 * bm ^ 2 * k ^ 2 - 25 * bm ^ 2 * k + 10 * bm * bn * k ^ 2 - 24 * bm * bn * k +
      16 * bm * k ^ 3 - 38 * bm * k ^ 2 + 6 * bn * k ^ 3 - 24 * bn * k ^ 2 + 6 * k ^ 4 - 18 * k ^ 3 with hquart_def
  have h1S : 0 < 1 - S := by linarith
  have hf1_pos : 0 < f1 := by
    by_contra hf1_le
    have hf1_le' : f1 ≤ 0 := not_lt.mp hf1_le
    rcases lt_or_le (bm + k) 2 with hm_lt | hm_ge
    · have hnum_neg : numS < 0 := by
        rw [hnum_def]
        exact mpmp_f1_le_zero_numS_neg hbm hk hm_lt (by rw [← hf1_def]; exact hf1_le')
      have hden_pos : 0 < den_part := by
        by_contra hden_le
        have hden_le' : den_part ≤ 0 := not_lt.mp hden_le
        have hle0 : S * bm * den_part ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hS0 hbm).le hden_le'
        have hstat' : S * bm * den_part + numS = 0 := hstat
        linarith
      have hid_comp : bm * den_part + numS = 3 * (bm + k) * f1 := by
        rw [hden_def, hnum_def, hf1_def]; ring
      have hstat' : S * bm * den_part + numS = 0 := hstat
      have hcomp2 : (1 - S) * bm * den_part = 3 * (bm + k) * f1 := by linarith
      have hlhs : 0 < (1 - S) * bm * den_part := by positivity
      have hrhs : 3 * (bm + k) * f1 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hf1_le'
      linarith
    · have hid2 : f1 = (bm + bn + k) * (bm + k - 2) + (bm + k) := by rw [hf1_def]; ring
      have ha : 0 ≤ (bm + bn + k) * (bm + k - 2) := mul_nonneg (by linarith) (by linarith)
      linarith
  have hden_pos : 0 < den_part := by
    have hgap := mpmp_den_gt_two_f1 hbm hbn hk
    rw [← hf1_def, ← hden_def] at hgap
    linarith
  have hnum_neg : numS < 0 := by
    have hSbm : 0 < S * bm * den_part := by positivity
    have hstat' : S * bm * den_part + numS = 0 := hstat
    linarith
  have hcub_neg : cub < 0 := by
    have hidc : 2 * numS - cub - bm * f1 = bm * k * (bm + bn + k + 1) := by
      rw [hnum_def, hcub_def, hf1_def]; ring
    have hnn : 0 ≤ bm * k * (bm + bn + k + 1) := by positivity
    have hbf : 0 < bm * f1 := mul_pos hbm hf1_pos
    linarith
  have hquart_neg : quart < 0 := by
    have hidq : (2 * bm + 2 * k) * numS - quart =
        bm ^ 4 + bm ^ 3 * bn + 4 * bm ^ 3 * k + bm ^ 3 + 3 * bm ^ 2 * bn * k + 5 * bm ^ 2 * k ^ 2 +
        9 * bm ^ 2 * k + 2 * bm * bn * k ^ 2 + 6 * bm * bn * k + 2 * bm * k ^ 3 + 20 * bm * k ^ 2 +
        12 * bn * k ^ 2 + 12 * k ^ 3 := by
      rw [hnum_def, hquart_def]; ring
    have hnn : 0 ≤ bm ^ 4 + bm ^ 3 * bn + 4 * bm ^ 3 * k + bm ^ 3 + 3 * bm ^ 2 * bn * k +
        5 * bm ^ 2 * k ^ 2 + 9 * bm ^ 2 * k + 2 * bm * bn * k ^ 2 + 6 * bm * bn * k +
        2 * bm * k ^ 3 + 20 * bm * k ^ 2 + 12 * bn * k ^ 2 + 12 * k ^ 3 := by positivity
    have h1 : (2 * bm + 2 * k) * numS < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hnum_neg
    linarith
  exact ⟨hf1_pos, hden_pos, hnum_neg, hcub_neg, hquart_neg⟩

/-- Chamber `++--` (`L6b`): `Q_mm ≤ 0` implies `s ≤ s_max` (cleared-denominator) and uniform bounds `1 ≤ s_max ≤ 2`, `ap ≤ 2`, `bp ≤ 1`. -/
theorem ppmm_q_le_zero_s_le_smax {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 < s)
    (hQ : ((1 - x) * s) ^ 2 + (x * s - 1) * ((1 - x) * s) + x * s * (x * s - 2) / 3 ≤ 0) :
    (x ^ 2 - 3 * x + 3) * s ≤ 3 - x ∧
    1 ≤ x ^ 2 - 3 * x + 3 ∧
    (x ^ 2 - 3 * x + 3) ≤ (3 - x) ∧
    (3 - x) ≤ 2 * (x ^ 2 - 3 * x + 3) ∧
    x * (3 - x) ≤ 2 * (x ^ 2 - 3 * x + 3) ∧
    (1 - x) * (3 - x) ≤ x ^ 2 - 3 * x + 3 := by
  have hidQ :
      ((1 - x) * s) ^ 2 + (x * s - 1) * ((1 - x) * s) + x * s * (x * s - 2) / 3 =
      s * ((x ^ 2 - 3 * x + 3) * s - (3 - x)) / 3 := by ring
  rw [hidQ] at hQ
  have hsmax : (x ^ 2 - 3 * x + 3) * s ≤ 3 - x := by
    by_contra hgt
    have hpos : 0 < s * ((x ^ 2 - 3 * x + 3) * s - (3 - x)) / 3 := by
      have : 0 < (x ^ 2 - 3 * x + 3) * s - (3 - x) := by linarith
      positivity
    linarith
  have hd1 : 1 ≤ x ^ 2 - 3 * x + 3 := by
    have hid : x ^ 2 - 3 * x + 3 = (1 - x) ^ 2 + (1 - x) + 1 := by ring
    nlinarith [sq_nonneg (1 - x)]
  have hd2 : x ^ 2 - 3 * x + 3 ≤ 3 - x := by
    have hid : (3 - x) - (x ^ 2 - 3 * x + 3) = x * (2 - x) := by ring
    have hnn : 0 ≤ x * (2 - x) := mul_nonneg hx0 (by linarith)
    linarith
  have hd3 : 3 - x ≤ 2 * (x ^ 2 - 3 * x + 3) := by
    have hid : 2 * (x ^ 2 - 3 * x + 3) - (3 - x) = 2 * (1 - x) ^ 2 + (1 - x) := by ring
    nlinarith [sq_nonneg (1 - x)]
  have hd4 : x * (3 - x) ≤ 2 * (x ^ 2 - 3 * x + 3) := by
    have hid : 2 * (x ^ 2 - 3 * x + 3) - x * (3 - x) = 3 * (1 - x) * (2 - x) := by ring
    have hnn : 0 ≤ 3 * (1 - x) * (2 - x) := by nlinarith
    linarith
  have hd5 : (1 - x) * (3 - x) ≤ x ^ 2 - 3 * x + 3 := by
    have hid : (x ^ 2 - 3 * x + 3) - (1 - x) * (3 - x) = x := by ring
    linarith
  exact ⟨hsmax, hd1, hd2, hd3, hd4, hd5⟩

/-- Chamber `++--` (`L6b`): `-P0 > 0` for all `x ∈ [0, 1]`, `0 < s ≤ s_max`. -/
theorem ppmm_neg_P0_pos {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 < s)
    (hsm : (x ^ 2 - 3 * x + 3) * s ≤ 3 - x) :
    0 < -((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
        3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2) := by
  set y := 1 - x with hy_def
  set d := x ^ 2 - 3 * x + 3 with hd_def
  have hy0 : 0 ≤ y := by rw [hy_def]; linarith
  have hd_pos : 0 < d := by
    have hid : d = y ^ 2 + y + 1 := by simp [d, y]; ring
    nlinarith [sq_nonneg y]
  have hid_P0 :
      -((x * s) ^ 3 + 4 * (x * s) ^ 2 * (y * s) + 6 * (x * s) * (y * s) ^ 2 -
        3 * (x * s) ^ 2 - 8 * (x * s) * (y * s) - 6 * (y * s) ^ 2) =
      s ^ 2 * ((x ^ 2 - 4 * x + 6) - x * (3 * x ^ 2 - 8 * x + 6) * s) := by
    simp [y]; ring
  have hq3_pos : 0 ≤ x * (3 * x ^ 2 - 8 * x + 6) := by
    have hid : 3 * x ^ 2 - 8 * x + 6 = 3 * y ^ 2 + 2 * y + 1 := by simp [y]; ring
    nlinarith [sq_nonneg y]
  have hpoly :
      d * (x ^ 2 - 4 * x + 6) - x * (3 * x ^ 2 - 8 * x + 6) * (3 - x) =
      18 * y ^ 4 + 24 * y ^ 3 * x + 15 * y ^ 2 * x ^ 2 + 6 * y * x ^ 3 + x ^ 4 := by
    simp [d, y]; ring
  have hbern_pos : 0 < 18 * y ^ 4 + 24 * y ^ 3 * x + 15 * y ^ 2 * x ^ 2 + 6 * y * x ^ 3 + x ^ 4 := by
    have hsum1 : x + y = 1 := by simp [y]
    have hxy : 1 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
    have hxy4 : 1 ≤ 8 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
    have hnn : 0 ≤ 17 * y ^ 4 + 24 * y ^ 3 * x + 15 * y ^ 2 * x ^ 2 + 6 * y * x ^ 3 := by positivity
    linarith
  have hd_mul : x * (3 * x ^ 2 - 8 * x + 6) * (d * s) ≤ x * (3 * x ^ 2 - 8 * x + 6) * (3 - x) := by
    have hsm' : d * s ≤ 3 - x := by rw [hd_def]; exact hsm
    exact mul_le_mul_of_nonneg_left hsm' hq3_pos
  have hind : 0 < d * ((x ^ 2 - 4 * x + 6) - x * (3 * x ^ 2 - 8 * x + 6) * s) := by
    linarith
  have hquot_pos : 0 < (x ^ 2 - 4 * x + 6) - x * (3 * x ^ 2 - 8 * x + 6) * s := by
    by_contra hle
    have : d * ((x ^ 2 - 4 * x + 6) - x * (3 * x ^ 2 - 8 * x + 6) * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd_pos.le (not_lt.mp hle)
    linarith
  rw [hid_P0]
  have hs2 : 0 < s ^ 2 := by positivity
  exact mul_pos hs2 hquot_pos

/-- Chamber `++--` (`L6b`): homogenized Bernstein certificates ensuring `0 < C5 + C6 * s + C7 * s ^ 2` for `x ∈ [0, 1]`, `s ≤ s_max`. -/
theorem ppmm_bernstein_quad_pos {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hsm : (x ^ 2 - 3 * x + 3) * s ≤ 3 - x) :
    0 < (-3 * (x - 2) * (x + 2) * (x ^ 2 - 4 * x + 6)) +
        (-2 * (x ^ 6 - 5 * x ^ 5 - 2 * x ^ 4 + 38 * x ^ 3 - 61 * x ^ 2 + 20 * x + 18)) * s +
        (-x * (2 * x ^ 6 - 13 * x ^ 5 + 32 * x ^ 4 - 26 * x ^ 3 - 26 * x ^ 2 + 64 * x - 36)) * s ^ 2 := by
  set y := 1 - x with hy_def
  set d := x ^ 2 - 3 * x + 3 with hd_def
  set r := (3 - x) - d * s with hr_def
  set C5 := -3 * (x - 2) * (x + 2) * (x ^ 2 - 4 * x + 6) with hC5_def
  set C6 := -2 * (x ^ 6 - 5 * x ^ 5 - 2 * x ^ 4 + 38 * x ^ 3 - 61 * x ^ 2 + 20 * x + 18) with hC6_def
  set C7 := -x * (2 * x ^ 6 - 13 * x ^ 5 + 32 * x ^ 4 - 26 * x ^ 3 - 26 * x ^ 2 + 64 * x - 36) with hC7_def
  have hy0 : 0 ≤ y := by rw [hy_def]; linarith
  have hr0 : 0 ≤ r := by rw [hr_def]; linarith
  have hd_pos : 0 < d := by
    have : d = y ^ 2 + y + 1 := by simp [d, y]; ring
    nlinarith [sq_nonneg y]
  have hid_c7 : C7 = x * (36 * y ^ 6 + 152 * y ^ 5 * x + 246 * y ^ 4 * x ^ 2 +
      210 * y ^ 3 * x ^ 3 + 102 * y ^ 2 * x ^ 4 + 27 * y * x ^ 5 + 3 * x ^ 6) := by
    simp [C7, y]; ring
  have hC7_nn : 0 ≤ C7 := by
    rw [hid_c7]
    positivity
  have hid_deriv : d * (-C6 - 6) - 2 * (3 - x) * C7 =
      y * (90 * y ^ 7 + 534 * y ^ 6 * x + 1218 * y ^ 5 * x ^ 2 + 1484 * y ^ 4 * x ^ 3 +
        1074 * y ^ 3 * x ^ 4 + 468 * y ^ 2 * x ^ 5 + 114 * y * x ^ 6 + 12 * x ^ 7) := by
    simp [d, C6, C7, y]; ring
  have hderiv_pos : 0 < d * (-C6) - 2 * (3 - x) * C7 := by
    have hnn : 0 ≤ d * (-C6 - 6) - 2 * (3 - x) * C7 := by
      rw [hid_deriv]
      positivity
    linarith
  have hid_val : d ^ 2 * C5 + d * (3 - x) * C6 + (3 - x) ^ 2 * C7 =
      3 * (y ^ 2 + 1) * (3 * y ^ 2 + 2 * y + 1) * (9 * y ^ 3 + 11 * y ^ 2 * x + 5 * y * x ^ 2 + x ^ 3) := by
    simp [d, C5, C6, C7, y]; ring
  have hval_pos : 0 < d ^ 2 * C5 + d * (3 - x) * C6 + (3 - x) ^ 2 * C7 := by
    rw [hid_val]
    have hxy3 : 0 < 9 * y ^ 3 + 11 * y ^ 2 * x + 5 * y * x ^ 2 + x ^ 3 := by
      have hid3 : 9 * y ^ 3 + 11 * y ^ 2 * x + 5 * y * x ^ 2 + x ^ 3 =
          8 * y ^ 3 + 8 * y ^ 2 * x + 2 * y * x ^ 2 + (y + x) ^ 3 := by ring
      have h1 : (y + x) ^ 3 = 1 := by simp [y]
      have hnn : 0 ≤ 8 * y ^ 3 + 8 * y ^ 2 * x + 2 * y * x ^ 2 := by positivity
      linarith
    have ha : 0 < y ^ 2 + 1 := by nlinarith [sq_nonneg y]
    have hb : 0 < 3 * y ^ 2 + 2 * y + 1 := by nlinarith [sq_nonneg y]
    positivity
  have hid_quad :
      d ^ 2 * (C5 + C6 * s + C7 * s ^ 2) =
      (d ^ 2 * C5 + d * (3 - x) * C6 + (3 - x) ^ 2 * C7) +
      r * (d * (-C6) - 2 * (3 - x) * C7) + C7 * r ^ 2 := by
    simp [r]; ring
  have hprod_pos : 0 < d ^ 2 * (C5 + C6 * s + C7 * s ^ 2) := by
    rw [hid_quad]
    have ht1 : 0 ≤ r * (d * (-C6) - 2 * (3 - x) * C7) := mul_nonneg hr0 (le_of_lt hderiv_pos)
    have ht2 : 0 ≤ C7 * r ^ 2 := mul_nonneg hC7_nn (sq_nonneg r)
    linarith
  by_contra hle
  have hle' : C5 + C6 * s + C7 * s ^ 2 ≤ 0 := not_lt.mp hle
  have hd2 : 0 < d ^ 2 := by positivity
  have hbad : d ^ 2 * (C5 + C6 * s + C7 * s ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd2.le hle'
  linarith

/-- Chamber `++--` (`L6b`): `-P0 - 4 * bp ^ 3 > 0` for all `x ≤ 1`, `0 < s ≤ s_max`. -/
theorem ppmm_negP0_sub_4bp3_pos {x s : ℝ} (hx1 : x ≤ 1) (hs : 0 < s)
    (hsm : (x ^ 2 - 3 * x + 3) * s ≤ 3 - x) :
    0 < -((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
          3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2) -
        4 * ((1 - x) * s) ^ 3 := by
  set y := 1 - x with hy_def
  set d := x ^ 2 - 3 * x + 3 with hd_def
  have hy0 : 0 ≤ y := by rw [hy_def]; linarith
  have hd_pos : 0 < d := by
    have : d = y ^ 2 + y + 1 := by simp [d, y]; ring
    nlinarith [sq_nonneg y]
  have hid_diff :
      -((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
          3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2) -
        4 * ((1 - x) * s) ^ 3 =
      s ^ 2 * ((x ^ 2 - 4 * x + 6) - (2 - x) * (x ^ 2 - 2 * x + 2) * s) := by ring
  have hslope_s : 0 ≤ (2 - x) * (x ^ 2 - 2 * x + 2) := by
    have h2x : 0 ≤ 2 - x := by linarith
    have hx2 : 0 ≤ x ^ 2 - 2 * x + 2 := by
      have : x ^ 2 - 2 * x + 2 = (x - 1) ^ 2 + 1 := by ring
      nlinarith [sq_nonneg (x - 1)]
    exact mul_nonneg h2x hx2
  have hid_smax :
      d * (x ^ 2 - 4 * x + 6) - (2 - x) * (x ^ 2 - 2 * x + 2) * (3 - x) =
      3 * y ^ 2 + 2 * y + 1 := by
    simp [d, y]; ring
  have heval_pos : 0 < d * (x ^ 2 - 4 * x + 6) - (2 - x) * (x ^ 2 - 2 * x + 2) * (3 - x) := by
    rw [hid_smax]; nlinarith [sq_nonneg y]
  have hmul_s : (2 - x) * (x ^ 2 - 2 * x + 2) * (d * s) ≤
      (2 - x) * (x ^ 2 - 2 * x + 2) * (3 - x) := by
    have hsm' : d * s ≤ 3 - x := by rw [hd_def]; exact hsm
    exact mul_le_mul_of_nonneg_left hsm' hslope_s
  have hd_rem : 0 < d * ((x ^ 2 - 4 * x + 6) - (2 - x) * (x ^ 2 - 2 * x + 2) * s) := by
    linarith
  have hq_rem : 0 < (x ^ 2 - 4 * x + 6) - (2 - x) * (x ^ 2 - 2 * x + 2) * s := by
    by_contra hle
    have hbad : d * ((x ^ 2 - 4 * x + 6) - (2 - x) * (x ^ 2 - 2 * x + 2) * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd_pos.le (not_lt.mp hle)
    linarith
  rw [hid_diff]
  exact mul_pos (sq_pos_of_pos hs) hq_rem

private theorem ppmm_hid_ab (ap bp bm P0 : ℝ)
    (hP0 : P0 = ap ^ 3 + 4 * ap ^ 2 * bp + 6 * ap * bp ^ 2 - 3 * ap ^ 2 - 8 * ap * bp - 6 * bp ^ 2) :
    (3 * (bm - bp) * (1 - ap) + ap * (ap - 2)) * (4 * bp ^ 3) ^ 2 +
      3 * (bm * (ap - 1 - 2 * bp) + bp ^ 2) * (4 * bp ^ 3) * (-P0) + 3 * (2 * bm * bp) * P0 ^ 2 =
    2 * bp * (3 * ap ^ 7 + 27 * ap ^ 6 * bp - 18 * ap ^ 6 + 102 * ap ^ 5 * bp ^ 2 - 138 * ap ^ 5 * bp +
      27 * ap ^ 5 + 210 * ap ^ 4 * bp ^ 3 - 432 * ap ^ 4 * bp ^ 2 + 171 * ap ^ 4 * bp +
      246 * ap ^ 3 * bp ^ 4 - 708 * ap ^ 3 * bp ^ 3 + 426 * ap ^ 3 * bp ^ 2 + 152 * ap ^ 2 * bp ^ 5 -
      618 * ap ^ 2 * bp ^ 4 + 522 * ap ^ 2 * bp ^ 3 + 36 * ap * bp ^ 6 - 256 * ap * bp ^ 5 +
      312 * ap * bp ^ 4 - 36 * bp ^ 6 + 72 * bp ^ 5) +
    6 * bp * (bm - (ap + bp)) * (-P0 - 4 * bp ^ 3) * (-P0 + 2 * (ap - 1) * bp ^ 2) := by
  rw [hP0]
  ring

private theorem ppmm_hid_xs (x s : ℝ) :
    2 * ((1 - x) * s) * (3 * (x * s) ^ 7 + 27 * (x * s) ^ 6 * ((1 - x) * s) - 18 * (x * s) ^ 6 +
      102 * (x * s) ^ 5 * ((1 - x) * s) ^ 2 - 138 * (x * s) ^ 5 * ((1 - x) * s) + 27 * (x * s) ^ 5 +
      210 * (x * s) ^ 4 * ((1 - x) * s) ^ 3 - 432 * (x * s) ^ 4 * ((1 - x) * s) ^ 2 + 171 * (x * s) ^ 4 * ((1 - x) * s) +
      246 * (x * s) ^ 3 * ((1 - x) * s) ^ 4 - 708 * (x * s) ^ 3 * ((1 - x) * s) ^ 3 + 426 * (x * s) ^ 3 * ((1 - x) * s) ^ 2 +
      152 * (x * s) ^ 2 * ((1 - x) * s) ^ 5 - 618 * (x * s) ^ 2 * ((1 - x) * s) ^ 4 + 522 * (x * s) ^ 2 * ((1 - x) * s) ^ 3 +
      36 * (x * s) * ((1 - x) * s) ^ 6 - 256 * (x * s) * ((1 - x) * s) ^ 5 + 312 * (x * s) * ((1 - x) * s) ^ 4 -
      36 * ((1 - x) * s) ^ 6 + 72 * ((1 - x) * s) ^ 5) =
    2 * s ^ 6 * (1 - x) * ((-3 * (x - 2) * (x + 2) * (x ^ 2 - 4 * x + 6)) +
      (-2 * (x ^ 6 - 5 * x ^ 5 - 2 * x ^ 4 + 38 * x ^ 3 - 61 * x ^ 2 + 20 * x + 18)) * s +
      (-x * (2 * x ^ 6 - 13 * x ^ 5 + 32 * x ^ 4 - 26 * x ^ 3 - 26 * x ^ 2 + 64 * x - 36)) * s ^ 2) := by
  ring

/-- Chamber `++--` (`L6b`): asymptotic limit positivity `-P0 + 2 * (ap - 1) * bp ^ 2 > 0` for `bm → ∞`. -/
theorem ppmm_bm_limit_pos {x s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 < s)
    (hsm : (x ^ 2 - 3 * x + 3) * s ≤ 3 - x) :
    0 < -((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
          3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2) +
        2 * (x * s - 1) * ((1 - x) * s) ^ 2 := by
  set y := 1 - x with hy_def
  set d := x ^ 2 - 3 * x + 3 with hd_def
  have hy0 : 0 ≤ y := by rw [hy_def]; linarith
  have hd_pos : 0 < d := by
    have : d = y ^ 2 + y + 1 := by simp [d, y]; ring
    nlinarith [sq_nonneg y]
  have hid_H :
      -((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
          3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2) +
        2 * (x * s - 1) * ((1 - x) * s) ^ 2 =
      s ^ 2 * ((4 - x ^ 2) - x * (x - 2) ^ 2 * s) := by ring
  have hslope : 0 ≤ x * (x - 2) ^ 2 := mul_nonneg hx0 (sq_nonneg (x - 2))
  have hid_eval :
      d * (4 - x ^ 2) - x * (x - 2) ^ 2 * (3 - x) =
      (2 - x) * (4 * y ^ 2 + y + 1) := by
    simp [d, y]; ring
  have heval_pos : 0 < d * (4 - x ^ 2) - x * (x - 2) ^ 2 * (3 - x) := by
    rw [hid_eval]
    have h2 : 0 < 2 - x := by linarith
    have h4 : 0 < 4 * y ^ 2 + y + 1 := by nlinarith [sq_nonneg y]
    exact mul_pos h2 h4
  have hmul : x * (x - 2) ^ 2 * (d * s) ≤ x * (x - 2) ^ 2 * (3 - x) := by
    have hsm' : d * s ≤ 3 - x := by rw [hd_def]; exact hsm
    exact mul_le_mul_of_nonneg_left hsm' hslope
  have hd_H : 0 < d * ((4 - x ^ 2) - x * (x - 2) ^ 2 * s) := by linarith
  have hq : 0 < (4 - x ^ 2) - x * (x - 2) ^ 2 * s := by
    by_contra hle
    have : d * ((4 - x ^ 2) - x * (x - 2) ^ 2 * s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd_pos.le (not_lt.mp hle)
    linarith
  rw [hid_H]
  exact mul_pos (sq_pos_of_pos hs) hq

/-- Chamber `++--` (`L6b`): cleared-denominator `bm * ∂_{bp} F_{++--} > 0` on the entire `∂_{bm} F_{++--} ≤ 0` region. -/
theorem ppmm_df_dbp_pos_on_dF_dbm_le_zero {x s bm q : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hs : 0 < s) (hsm : (x ^ 2 - 3 * x + 3) * s ≤ 3 - x)
    (hbm : s ≤ bm) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdbm : q * (-((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
        3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2)) ≤ 4 * ((1 - x) * s) ^ 3) :
    0 < 2 * bm * ((1 - x) * s) +
        q * (bm * (x * s - 1 - 2 * ((1 - x) * s)) + ((1 - x) * s) ^ 2) +
        q ^ 2 * ((bm - (1 - x) * s) * (1 - x * s) + (x * s) * (x * s - 2) / 3) := by
  suffices hcore :
      ∀ (ap bp P0 C B A qm C5 C6 C7 : ℝ),
        ap = x * s → bp = (1 - x) * s →
        P0 = ap ^ 3 + 4 * ap ^ 2 * bp + 6 * ap * bp ^ 2 - 3 * ap ^ 2 - 8 * ap * bp - 6 * bp ^ 2 →
        C = 2 * bm * bp → B = bm * (ap - 1 - 2 * bp) + bp ^ 2 →
        A = (bm - bp) * (1 - ap) + ap * (ap - 2) / 3 → qm = 4 * bp ^ 3 / (-P0) →
        C5 = -3 * (x - 2) * (x + 2) * (x ^ 2 - 4 * x + 6) →
        C6 = -2 * (x ^ 6 - 5 * x ^ 5 - 2 * x ^ 4 + 38 * x ^ 3 - 61 * x ^ 2 + 20 * x + 18) →
        C7 = -x * (2 * x ^ 6 - 13 * x ^ 5 + 32 * x ^ 4 - 26 * x ^ 3 - 26 * x ^ 2 + 64 * x - 36) →
        0 < A * q ^ 2 + B * q + C by
    have hres := hcore (x * s) ((1 - x) * s)
      ((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) + 6 * (x * s) * ((1 - x) * s) ^ 2 -
        3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) - 6 * ((1 - x) * s) ^ 2)
      (2 * bm * ((1 - x) * s))
      (bm * (x * s - 1 - 2 * ((1 - x) * s)) + ((1 - x) * s) ^ 2)
      ((bm - (1 - x) * s) * (1 - x * s) + (x * s) * (x * s - 2) / 3)
      (4 * ((1 - x) * s) ^ 3 / (-((x * s) ^ 3 + 4 * (x * s) ^ 2 * ((1 - x) * s) +
        6 * (x * s) * ((1 - x) * s) ^ 2 - 3 * (x * s) ^ 2 - 8 * (x * s) * ((1 - x) * s) -
        6 * ((1 - x) * s) ^ 2)))
      (-3 * (x - 2) * (x + 2) * (x ^ 2 - 4 * x + 6))
      (-2 * (x ^ 6 - 5 * x ^ 5 - 2 * x ^ 4 + 38 * x ^ 3 - 61 * x ^ 2 + 20 * x + 18))
      (-x * (2 * x ^ 6 - 13 * x ^ 5 + 32 * x ^ 4 - 26 * x ^ 3 - 26 * x ^ 2 + 64 * x - 36))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hid_goal :
        2 * bm * ((1 - x) * s) +
          q * (bm * (x * s - 1 - 2 * ((1 - x) * s)) + ((1 - x) * s) ^ 2) +
          q ^ 2 * ((bm - (1 - x) * s) * (1 - x * s) + (x * s) * (x * s - 2) / 3) =
        ((bm - (1 - x) * s) * (1 - x * s) + (x * s) * (x * s - 2) / 3) * q ^ 2 +
          (bm * (x * s - 1 - 2 * ((1 - x) * s)) + ((1 - x) * s) ^ 2) * q +
          2 * bm * ((1 - x) * s) := by ring
    rw [hid_goal]
    exact hres
  intro ap bp P0 C B A qm C5 C6 C7 hap_def hbp_def hP0_def hC_def hB_def hA_def hqm_def hC5_def hC6_def hC7_def
  have hnegP0 : 0 < -P0 := by
    rw [hP0_def, hap_def, hbp_def]
    exact ppmm_neg_P0_pos (le_of_lt hx0) (le_of_lt hx1) hs hsm
  have hbp_pos : 0 < bp := by
    rw [hbp_def]; exact mul_pos (by linarith) hs
  have hap_pos : 0 < ap := by
    rw [hap_def]; exact mul_pos hx0 hs
  have hq_le_qm : q ≤ qm := by
    have hdbm' : q * (-P0) ≤ 4 * bp ^ 3 := by
      rw [hP0_def, hap_def, hbp_def]; exact hdbm
    rw [hqm_def]
    exact (le_div_iff₀ hnegP0).mpr hdbm'
  have hqm_pos : 0 < qm := by
    rw [hqm_def]; exact div_pos (by positivity) hnegP0
  have hns4 : 0 < -P0 - 4 * bp ^ 3 := by
    rw [hP0_def, hap_def, hbp_def]
    exact ppmm_negP0_sub_4bp3_pos (le_of_lt hx1) hs hsm
  have hf_at_qm : 0 < A * qm ^ 2 + B * qm + C := by
    have hquad_pos : 0 < C5 + C6 * s + C7 * s ^ 2 := by
      rw [hC5_def, hC6_def, hC7_def]
      exact ppmm_bernstein_quad_pos (le_of_lt hx0) (le_of_lt hx1) hsm
    have hH_pos : 0 < -P0 + 2 * (ap - 1) * bp ^ 2 := by
      rw [hP0_def, hap_def, hbp_def]
      exact ppmm_bm_limit_pos (le_of_lt hx0) (le_of_lt hx1) hs hsm
    have hqm_mul : qm * (-P0) = 4 * bp ^ 3 := by
      rw [hqm_def]; exact div_mul_cancel₀ _ (ne_of_gt hnegP0)
    have h3A : 3 * A = 3 * (bm - bp) * (1 - ap) + ap * (ap - 2) := by rw [hA_def]; ring
    have hid_clear :
        3 * P0 ^ 2 * (A * qm ^ 2 + B * qm + C) =
        (3 * A) * (4 * bp ^ 3) ^ 2 + 3 * B * (4 * bp ^ 3) * (-P0) + 3 * C * P0 ^ 2 := by
      have h1 : 3 * P0 ^ 2 * (A * qm ^ 2 + B * qm + C) =
          (3 * A) * (qm * (-P0)) ^ 2 + 3 * B * (qm * (-P0)) * (-P0) + 3 * C * P0 ^ 2 := by ring
      rw [h1, hqm_mul]
    have hid_poly :
        (3 * A) * (4 * bp ^ 3) ^ 2 + 3 * B * (4 * bp ^ 3) * (-P0) + 3 * C * P0 ^ 2 =
        2 * s ^ 6 * (1 - x) * (C5 + C6 * s + C7 * s ^ 2) +
        6 * bp * (bm - s) * (-P0 - 4 * bp ^ 3) * (-P0 + 2 * (ap - 1) * bp ^ 2) := by
      rw [h3A, hB_def, hC_def]
      have hab := ppmm_hid_ab ap bp bm P0 hP0_def
      have hbm_s : ap + bp = s := by rw [hap_def, hbp_def]; ring
      rw [hbm_s] at hab
      have hxs' :
          2 * bp * (3 * ap ^ 7 + 27 * ap ^ 6 * bp - 18 * ap ^ 6 + 102 * ap ^ 5 * bp ^ 2 - 138 * ap ^ 5 * bp +
            27 * ap ^ 5 + 210 * ap ^ 4 * bp ^ 3 - 432 * ap ^ 4 * bp ^ 2 + 171 * ap ^ 4 * bp +
            246 * ap ^ 3 * bp ^ 4 - 708 * ap ^ 3 * bp ^ 3 + 426 * ap ^ 3 * bp ^ 2 + 152 * ap ^ 2 * bp ^ 5 -
            618 * ap ^ 2 * bp ^ 4 + 522 * ap ^ 2 * bp ^ 3 + 36 * ap * bp ^ 6 - 256 * ap * bp ^ 5 +
            312 * ap * bp ^ 4 - 36 * bp ^ 6 + 72 * bp ^ 5) =
          2 * s ^ 6 * (1 - x) * (C5 + C6 * s + C7 * s ^ 2) := by
        rw [hap_def, hbp_def, hC5_def, hC6_def, hC7_def]
        exact ppmm_hid_xs x s
      rw [hab, hxs']
    have hterm1 : 0 < 2 * s ^ 6 * (1 - x) * (C5 + C6 * s + C7 * s ^ 2) := by
      have h1x : 0 < 1 - x := by linarith
      positivity
    have hterm2 : 0 ≤ 6 * bp * (bm - s) * (-P0 - 4 * bp ^ 3) * (-P0 + 2 * (ap - 1) * bp ^ 2) := by
      have h1 : 0 ≤ bm - s := by linarith
      positivity
    have hprod_pos : 0 < 3 * P0 ^ 2 * (A * qm ^ 2 + B * qm + C) := by
      rw [hid_clear, hid_poly]
      linarith
    have hP02_eq : P0 ^ 2 = (-P0) ^ 2 := by ring
    have hp02 : 0 < 3 * P0 ^ 2 := by
      rw [hP02_eq]; exact mul_pos (by norm_num) (sq_pos_of_pos hnegP0)
    by_contra hle
    have hbad : 3 * P0 ^ 2 * (A * qm ^ 2 + B * qm + C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hp02.le (not_lt.mp hle)
    linarith
  have hf_0 : 0 < C := by
    have hbm_pos : 0 < bm := by linarith
    rw [hC_def]; exact mul_pos (mul_pos (by norm_num) hbm_pos) hbp_pos
  rcases le_or_gt 1 ap with hap1 | hap_lt1
  · have hA_le : A ≤ 0 := by
      have hbm_bp : 0 ≤ bm - bp := by
        have hid : ap + bp = s := by rw [hap_def, hbp_def]; ring
        linarith only [hid, hbm, hap_pos]
      have h1ap : 1 - ap ≤ 0 := by linarith only [hap1]
      have hap2 : ap ≤ 2 := by
        have hd_pos : 0 < x ^ 2 - 3 * x + 3 := by
          have : x ^ 2 - 3 * x + 3 = (1 - x) ^ 2 + (1 - x) + 1 := by ring
          nlinarith [sq_nonneg (1 - x)]
        have hx2 : x * ((x ^ 2 - 3 * x + 3) * s) ≤ x * (3 - x) :=
          mul_le_mul_of_nonneg_left hsm hx0.le
        have hid_ap : 2 * (x ^ 2 - 3 * x + 3) - x * (3 - x) = 3 * (1 - x) * (2 - x) := by ring
        have h1x : 0 ≤ 1 - x := by linarith only [hx1]
        have h2x : 0 ≤ 2 - x := by linarith only [hx1]
        have hx3 : 0 ≤ 3 * (1 - x) * (2 - x) := by positivity
        have hprod2 : (x ^ 2 - 3 * x + 3) * ap ≤ 2 * (x ^ 2 - 3 * x + 3) := by
          have hrew : (x ^ 2 - 3 * x + 3) * ap = x * ((x ^ 2 - 3 * x + 3) * s) := by
            rw [hap_def]; ring
          linarith only [hx2, hid_ap, hx3, hrew]
        rcases le_or_gt ap 2 with hap_ok | hgt'
        · exact hap_ok
        · have hbad : (x ^ 2 - 3 * x + 3) * 2 < (x ^ 2 - 3 * x + 3) * ap :=
            mul_lt_mul_of_pos_left hgt' hd_pos
          linarith only [hprod2, hbad]
      have ht1 : (bm - bp) * (1 - ap) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hbm_bp h1ap
      have ht2 : ap * (ap - 2) / 3 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hap_pos.le (by linarith only [hap2])) (by norm_num)
      rw [hA_def]; linarith only [ht1, ht2]
    have hconc :
        qm * (A * q ^ 2 + B * q + C) - ((qm - q) * C + q * (A * qm ^ 2 + B * qm + C)) =
        (-A) * q * qm * (qm - q) := by ring
    have hrhs : 0 ≤ (-A) * q * qm * (qm - q) := by
      have hqmq : 0 ≤ qm - q := by linarith only [hq_le_qm]
      have hnA : 0 ≤ -A := by linarith only [hA_le]
      positivity
    have hmix : 0 < (qm - q) * C + q * (A * qm ^ 2 + B * qm + C) := by
      rcases eq_or_lt_of_le hq0 with rfl | hqp
      · simp [hqm_pos]; exact hf_0
      · have h1 : 0 ≤ (qm - q) * C := mul_nonneg (by linarith only [hq_le_qm]) (le_of_lt hf_0)
        have h2 : 0 < q * (A * qm ^ 2 + B * qm + C) := mul_pos hqp hf_at_qm
        linarith only [h1, h2]
    have hqm_f : 0 < qm * (A * q ^ 2 + B * q + C) := by linarith only [hconc, hrhs, hmix]
    rcases lt_or_le 0 (A * q ^ 2 + B * q + C) with hf_ok | hf_bad
    · exact hf_ok
    · have hbad : qm * (A * q ^ 2 + B * q + C) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hqm_pos.le hf_bad
      linarith only [hqm_f, hbad]
  · have hc_bm : ∀ t : ℝ, 0 ≤ t → t ≤ qm → (ap - 1 - 2 * bp) + 2 * t * (1 - ap) < 0 := by
      intro t ht0 htqm
      have hnegP0_expr : -P0 = ap ^ 2 * (3 - ap) + 4 * ap * (2 - ap) * bp + 6 * (1 - ap) * bp ^ 2 := by
        rw [hP0_def]; ring
      have hcond_qm : 2 * qm * (1 - ap) < (1 - ap) + 2 * bp := by
        have hid_diff :
            (-P0) * ((1 - ap) + 2 * bp) - 8 * bp ^ 3 * (1 - ap) =
            ap ^ 2 * (3 - ap) * ((1 - ap) + 2 * bp) + 4 * ap * (2 - ap) * bp * ((1 - ap) + 2 * bp) +
            6 * (1 - ap) ^ 2 * bp ^ 2 + 4 * (1 - ap) * bp ^ 3 := by
          rw [hnegP0_expr]; ring
        have hpos_diff : 0 < (-P0) * ((1 - ap) + 2 * bp) - 8 * bp ^ 3 * (1 - ap) := by
          rw [hid_diff]
          have h1ap : 0 < 1 - ap := by linarith only [hap_lt1]
          have h3ap : 0 < 3 - ap := by linarith only [hap_lt1]
          have h2ap : 0 < 2 - ap := by linarith only [hap_lt1]
          positivity
        have hmul_qm : 2 * (qm * (-P0)) * (1 - ap) = 8 * bp ^ 3 * (1 - ap) := by
          have hqm_mul : qm * (-P0) = 4 * bp ^ 3 := by
            rw [hqm_def]; exact div_mul_cancel₀ _ (ne_of_gt hnegP0)
          rw [hqm_mul]; ring
        have heq_assoc : (-P0) * (2 * qm * (1 - ap)) = 2 * (qm * (-P0)) * (1 - ap) := by ring
        have hlt : (-P0) * (2 * qm * (1 - ap)) < (-P0) * ((1 - ap) + 2 * bp) := by
          linarith only [hpos_diff, hmul_qm, heq_assoc]
        rcases lt_or_le (2 * qm * (1 - ap)) ((1 - ap) + 2 * bp) with hok | hge_bad
        · exact hok
        · have hbad : (-P0) * ((1 - ap) + 2 * bp) ≤ (-P0) * (2 * qm * (1 - ap)) :=
            mul_le_mul_of_nonneg_left hge_bad (le_of_lt hnegP0)
          linarith only [hlt, hbad]
      have h1ap_nn : 0 ≤ 1 - ap := by linarith only [hap_lt1]
      have hlin_t : 2 * t * (1 - ap) ≤ 2 * qm * (1 - ap) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htqm (by norm_num)) h1ap_nn
      linarith only [hcond_qm, hlin_t]
    have hf_p_bm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (ap + bp) * (ap - 1 - 2 * bp) + bp ^ 2 + 2 * t * ((ap) * (1 - ap) + ap * (ap - 2) / 3) < 0 := by
      intro t ht0 ht1
      have hid1 : (ap) * (1 - ap) + ap * (ap - 2) / 3 = ap * (1 - 2 * ap) / 3 := by ring
      rw [hid1]
      have hconst : (ap + bp) * (ap - 1 - 2 * bp) + bp ^ 2 = -ap * (1 - ap) - bp * (1 + ap) - bp ^ 2 := by
        ring
      rw [hconst]
      rcases le_total (1 - 2 * ap) 0 with h12 | h12
      · have ha3 : ap * (1 - 2 * ap) / 3 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hap_pos.le h12) (by norm_num)
        have ht_term : 2 * t * (ap * (1 - 2 * ap) / 3) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) ht0) ha3
        have h1 : 0 < ap * (1 - ap) := mul_pos hap_pos (by linarith only [hap_lt1])
        have h2 : 0 ≤ bp * (1 + ap) := mul_nonneg hbp_pos.le (by linarith only [hap_pos])
        have h3 : 0 ≤ bp ^ 2 := sq_nonneg bp
        linarith only [ht_term, h1, h2, h3]
      · have ha3 : 0 ≤ ap * (1 - 2 * ap) / 3 :=
          div_nonneg (mul_nonneg hap_pos.le h12) (by norm_num)
        have ht_term : 2 * t * (ap * (1 - 2 * ap) / 3) ≤ 2 * (ap * (1 - 2 * ap) / 3) :=
          mul_le_mul_of_nonneg_right (by linarith only [ht1]) ha3
        have hid2 : -ap * (1 - ap) + 2 * (ap * (1 - 2 * ap) / 3) = -ap * (1 + ap) / 3 := by ring
        have h1 : 0 < ap * (1 + ap) / 3 :=
          div_pos (mul_pos hap_pos (by linarith only [hap_pos])) (by norm_num)
        have h2 : 0 ≤ bp * (1 + ap) := mul_nonneg hbp_pos.le (by linarith only [hap_pos])
        have h3 : 0 ≤ bp ^ 2 := sq_nonneg bp
        linarith only [ht_term, hid2, h1, h2, h3]
    have hdiff_id : (A * q ^ 2 + B * q + C) - (A * qm ^ 2 + B * qm + C) =
        (qm - q) * (-B - A * (q + qm)) := by ring
    have hbm_ge_sum : ap + bp ≤ bm := by
      have hid : ap + bp = s := by rw [hap_def, hbp_def]; ring
      linarith only [hid, hbm]
    have hslope_q : 0 ≤ -B - A * (q + qm) := by
      have hqm_lt1 : qm < 1 := by
        rw [hqm_def]
        exact (div_lt_one hnegP0).mpr (by linarith only [hns4])
      have hid_s : -B - A * (q + qm) =
          -( (bm - (ap + bp)) * ((ap - 1 - 2 * bp) + 2 * ((q + qm) / 2) * (1 - ap)) +
             ((ap + bp) * (ap - 1 - 2 * bp) + bp ^ 2 + 2 * ((q + qm) / 2) * (ap * (1 - ap) + ap * (ap - 2) / 3)) ) := by
        rw [hA_def, hB_def]; ring
      rw [hid_s]
      have ht0 : 0 ≤ (q + qm) / 2 := by linarith only [hq0, hqm_pos]
      have ht_qm : (q + qm) / 2 ≤ qm := by linarith only [hq_le_qm]
      have ht_1 : (q + qm) / 2 ≤ 1 := by linarith only [hq1, hqm_lt1]
      have h1 : (ap - 1 - 2 * bp) + 2 * ((q + qm) / 2) * (1 - ap) < 0 := hc_bm ((q + qm) / 2) ht0 ht_qm
      have h2 : (ap + bp) * (ap - 1 - 2 * bp) + bp ^ 2 + 2 * ((q + qm) / 2) * (ap * (1 - ap) + ap * (ap - 2) / 3) < 0 :=
        hf_p_bm ((q + qm) / 2) ht0 ht_1
      have hprod1 : (bm - (ap + bp)) * ((ap - 1 - 2 * bp) + 2 * ((q + qm) / 2) * (1 - ap)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hbm_ge_sum]) (le_of_lt h1)
      linarith only [hprod1, h2]
    have hqmq : 0 ≤ qm - q := by linarith only [hq_le_qm]
    have hdiff_nn : 0 ≤ (A * q ^ 2 + B * q + C) - (A * qm ^ 2 + B * qm + C) := by
      rw [hdiff_id]
      exact mul_nonneg hqmq hslope_q
    linarith only [hf_at_qm, hdiff_nn]

/-- Chamber `++-+` (`L6b`): off-shell coercivity `∂_β F_{++-+}|_{b} - μ ∂_{bp} F_{++-+} > 0` for `α ≥ 1`. -/
theorem ppmp_ap_ge1_offshell {S ap bm u : ℝ} (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (hap1 : 1 ≤ ap) (hu0 : 0 < u) (hubm : u < bm) (huap : u < ap) :
    0 < (6 * S + 2) * ap ^ 2 * bm ^ 3 - 6 * S * (1 + S) * ap ^ 2 * bm * u ^ 2 +
        4 * S * ap ^ 2 * u ^ 3 + (1 - S) * (ap + 1) * u ^ 3 * (u - 2 * (1 + S) * bm) := by
  have h1 : (ap + 1) * u ≤ 2 * ap ^ 2 := by nlinarith
  have h2 : 0 < 2 * (1 + S) * bm - u := by nlinarith
  have hcomp :
      (1 - S) * (2 * ap ^ 2) * u ^ 2 * (2 * (1 + S) * bm - u) ≥
      (1 - S) * ((ap + 1) * u) * u ^ 2 * (2 * (1 + S) * bm - u) := by
    have hq : 0 ≤ 1 - S := by linarith
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hpos : 0 ≤ (1 - S) * u ^ 2 * (2 * (1 + S) * bm - u) := by positivity
    nlinarith
  have hid_red :
      (6 * S + 2) * ap ^ 2 * bm ^ 3 - 6 * S * (1 + S) * ap ^ 2 * bm * u ^ 2 + 4 * S * ap ^ 2 * u ^ 3 -
        (1 - S) * (2 * ap ^ 2) * u ^ 2 * (2 * (1 + S) * bm - u) =
      ap ^ 2 * (2 * S * (1 - S) * bm ^ 3 +
        2 * (1 + S) * (bm - u) * ((1 + S) * bm ^ 2 + ((1 + S) * bm - u) * u)) := by ring
  have hbm_u : 0 < bm - u := by linarith
  have hbm1S : 0 < (1 + S) * bm - u := by nlinarith
  have hrhs_pos :
      0 < ap ^ 2 * (2 * S * (1 - S) * bm ^ 3 +
        2 * (1 + S) * (bm - u) * ((1 + S) * bm ^ 2 + ((1 + S) * bm - u) * u)) := by
    have hap_pos : 0 < ap ^ 2 := sq_pos_of_pos (by linarith)
    have hbm_pos : 0 < bm := by linarith
    have h1S : 0 ≤ 1 - S := by linarith
    have h1Sp : 0 < 1 + S := by linarith
    have ha : 0 ≤ 2 * S * (1 - S) * bm ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS0) h1S) (pow_nonneg hbm_pos.le 3)
    have hb : 0 < 2 * (1 + S) * (bm - u) * ((1 + S) * bm ^ 2 + ((1 + S) * bm - u) * u) := by
      have hp1 : 0 < (1 + S) * bm ^ 2 := mul_pos h1Sp (sq_pos_of_pos hbm_pos)
      have hp2 : 0 ≤ ((1 + S) * bm - u) * u := mul_nonneg (le_of_lt hbm1S) (le_of_lt hu0)
      have h1S2 : 0 < 2 * (1 + S) * (bm - u) := mul_pos (mul_pos (by norm_num) h1Sp) hbm_u
      exact mul_pos h1S2 (by linarith)
    exact mul_pos hap_pos (add_pos_of_nonneg_of_pos ha hb)
  linarith

/-- Global `++++` gap (`L6b`): when `(1 - ap + bm) * q / 2 ≥ bm` and `ap ≤ u ≤ bm`, `F_{++--} - F_{++++}^* ≥ u^2 / 6 > 0`. -/
theorem ppmm_gap_lower_bound {q ap bm u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hap0 : 0 < ap)
    (hau : ap ≤ u) (hubm : u ≤ bm) (hb : bm ≤ (1 - ap + bm) * q / 2) :
    u ^ 2 / 6 <
      ((bm - u) - (1 - ap + bm) * q / 2) ^ 2 -
        q / (12 * bm) * (4 * u ^ 3 + 6 * q * (1 - ap) * u ^ 2 - 4 * q * ap * (2 - ap) * u + q * ap ^ 2 * (3 - ap)) := by
  set bstar := (1 - ap + bm) * q / 2 with hbstar_def
  have hap1 : ap < 1 := by
    by_contra hge
    have hge' : 1 ≤ ap := not_lt.mp hge
    have hbm_pos : 0 < bm := by linarith
    have h2q : 0 < 2 - q := by linarith
    have h2b : 2 * bm ≤ (1 - ap + bm) * q := by linarith
    have h1 : (2 - q) * bm ≤ (1 - ap) * q := by linarith
    have hpos : 0 < (2 - q) * bm := by positivity
    have hnp : (1 - ap) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hq0)
    linarith
  have hbm_pos : 0 < bm := by linarith
  have hu_pos : 0 < u := by linarith
  have hqbm : q * (1 - ap) / 2 = (bstar - bm) + (1 - q / 2) * bm := by
    simp [bstar]; ring
  have hap_poly : 0 < q * ap * (8 * u - 4 * ap * u - 3 * ap + ap ^ 2) := by
    have h2 : 8 * u - 4 * ap * u - 3 * ap + ap ^ 2 = u * (8 - 4 * ap) - ap * (3 - ap) := by ring
    have h84 : 0 < 8 - 4 * ap := by linarith
    have h3 : ap * (8 - 4 * ap) - ap * (3 - ap) = ap * (5 - 3 * ap) := by ring
    have h4 : ap * (8 - 4 * ap) ≤ u * (8 - 4 * ap) := mul_le_mul_of_nonneg_right hau (le_of_lt h84)
    have h5 : 0 < ap * (5 - 3 * ap) := mul_pos hap0 (by linarith)
    have hsub : 0 < 8 * u - 4 * ap * u - 3 * ap + ap ^ 2 := by linarith
    exact mul_pos (mul_pos hq0 hap0) hsub
  have hid_gap :
      4 * u ^ 3 + 6 * q * (1 - ap) * u ^ 2 - 4 * q * ap * (2 - ap) * u + q * ap ^ 2 * (3 - ap) =
      4 * u ^ 3 + 12 * ((bstar - bm) + (1 - q / 2) * bm) * u ^ 2 - q * ap * (8 * u - 4 * ap * u - 3 * ap + ap ^ 2) := by
    simp [bstar]; ring
  have hΔ_lt :
      q / (12 * bm) * (4 * u ^ 3 + 6 * q * (1 - ap) * u ^ 2 - 4 * q * ap * (2 - ap) * u + q * ap ^ 2 * (3 - ap)) <
      q * u ^ 3 / (3 * bm) + q * u ^ 2 / bm * (bstar - bm) + q * (1 - q / 2) * u ^ 2 := by
    have hbm12 : 0 < q / (12 * bm) := by positivity
    rw [hid_gap]
    have h1 : q / (12 * bm) * (4 * u ^ 3 + 12 * ((bstar - bm) + (1 - q / 2) * bm) * u ^ 2 -
        q * ap * (8 * u - 4 * ap * u - 3 * ap + ap ^ 2)) <
        q / (12 * bm) * (4 * u ^ 3 + 12 * ((bstar - bm) + (1 - q / 2) * bm) * u ^ 2) := by
      nlinarith
    have h2 : q / (12 * bm) * (4 * u ^ 3 + 12 * ((bstar - bm) + (1 - q / 2) * bm) * u ^ 2) =
        q * u ^ 3 / (3 * bm) + q * u ^ 2 / bm * (bstar - bm) + q * (1 - q / 2) * u ^ 2 := by
      field_simp [ne_of_gt hbm_pos]
      ring
    linarith
  have hbstar_bm : 0 ≤ bstar - bm := by rw [hbstar_def]; linarith
  have hterm_a : q * u ^ 3 / (3 * bm) ≤ q / 3 * u ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hqu : q * u ^ 3 ≤ q * u ^ 2 * bm := by
      rw [show q * u ^ 3 = (q * u ^ 2) * u by ring]
      exact mul_le_mul_of_nonneg_left hubm (mul_nonneg hq0.le (sq_nonneg u))
    linarith
  have hterm_b : q * u ^ 2 / bm * (bstar - bm) ≤ 2 * u * (bstar - bm) := by
    have hrew : q * u ^ 2 / bm * (bstar - bm) = q * u * (u * (bstar - bm)) / bm := by ring
    rw [hrew, div_le_iff₀ hbm_pos]
    have hqu2 : q * u ≤ 2 * bm := by nlinarith
    have hub : 0 ≤ u * (bstar - bm) := mul_nonneg (le_of_lt hu_pos) hbstar_bm
    have hmul : q * u * (u * (bstar - bm)) ≤ (2 * bm) * (u * (bstar - bm)) :=
      mul_le_mul_of_nonneg_right hqu2 hub
    linarith
  have hid_sq : ((bm - u) - bstar) ^ 2 = (bstar - bm) ^ 2 + 2 * u * (bstar - bm) + u ^ 2 := by ring
  have hq_rem : 0 < (1 - q) * (5 / 3 - q) / 2 * u ^ 2 := by
    have h1q : 0 < 1 - q := by linarith
    have h53 : 0 < 5 / 3 - q := by linarith
    positivity
  have hsq : 0 ≤ (bstar - bm) ^ 2 := sq_nonneg (bstar - bm)
  have hq_fac : (1 - (q / 3 + q * (1 - q / 2))) * u ^ 2 - u ^ 2 / 6 = (1 - q) * (5 / 3 - q) / 2 * u ^ 2 := by
    ring
  linarith [hid_sq, hΔ_lt, hterm_a, hterm_b, hq_fac, hq_rem, hsq]

/-- Chamber `-+-+` (`L5c`): for `α ≤ 1`, `∂_m F_{-+-+}(α, β, -m) > 0` for all `0 < β ≤ m ≤ α`. -/
theorem l5c_mpmp_ap_le1_mono {S ap bm m : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hbm : 0 < bm) (hbmm : bm ≤ m) (hmap : m ≤ ap) (hap1 : ap ≤ 1) :
    0 < 3 * S * (ap - m) * (ap * (1 - ap) + m * (1 + ap)) +
        (1 - S) * ((1 - ap) * (3 * (ap ^ 2 - m ^ 2) + bm * (3 * m - bm)) +
          ap * (3 * (ap - m) * (2 * m - bm) + bm * (3 * m - 2 * bm))) := by
  have hm_pos : 0 < m := by linarith
  have hap_pos : 0 < ap := by linarith
  have h1S : 0 < 1 - S := by linarith
  have ht1 : 0 ≤ 3 * S * (ap - m) * (ap * (1 - ap) + m * (1 + ap)) := by
    have ha : 0 ≤ ap - m := by linarith
    have hb : 0 ≤ ap * (1 - ap) + m * (1 + ap) := by nlinarith
    positivity
  have ht2a : 0 ≤ (1 - ap) * (3 * (ap ^ 2 - m ^ 2) + bm * (3 * m - bm)) := by
    have h1ap : 0 ≤ 1 - ap := by linarith
    have hdiff : 0 ≤ ap ^ 2 - m ^ 2 := by nlinarith
    have h3m : 0 ≤ 3 * m - bm := by linarith
    have hbm_prod : 0 ≤ bm * (3 * m - bm) := mul_nonneg (le_of_lt hbm) h3m
    exact mul_nonneg h1ap (by linarith)
  have ht2b : 0 < ap * (3 * (ap - m) * (2 * m - bm) + bm * (3 * m - 2 * bm)) := by
    have h2m : 0 ≤ 2 * m - bm := by linarith
    have ham : 0 ≤ ap - m := by linarith
    have ha1 : 0 ≤ 3 * (ap - m) * (2 * m - bm) := by positivity
    have h3m2 : 0 < 3 * m - 2 * bm := by linarith
    have ha2 : 0 < bm * (3 * m - 2 * bm) := mul_pos hbm h3m2
    exact mul_pos hap_pos (by linarith)
  exact add_pos_of_nonneg_of_pos ht1 (mul_pos h1S (add_pos_of_nonneg_of_pos ht2a ht2b))

#print axioms vVal_bounds
#print axioms coercivity_edge_bound
#print axioms quad_linear_lower_bound
#print axioms bias_pos_deriv_ppmm
#print axioms bias_pos_deriv_ppmp
#print axioms stop_loss_core
#print axioms exact_witness_half
#print axioms mpmm_stationarity_window
#print axioms mpmm_alpha_gt_one
#print axioms mpmm_deriv_signs
#print axioms mpmp_den_gt_two_f1
#print axioms mpmp_f1_le_zero_numS_neg
#print axioms mpmp_signs_pos
#print axioms ppmm_q_le_zero_s_le_smax
#print axioms ppmm_neg_P0_pos
#print axioms ppmm_bernstein_quad_pos
#print axioms ppmm_bm_limit_pos
#print axioms ppmm_df_dbp_pos_on_dF_dbm_le_zero
#print axioms ppmp_ap_ge1_offshell
#print axioms ppmm_gap_lower_bound
#print axioms l5c_mpmp_ap_le1_mono

end MaisO51
