import MaisO51.WinnerCount
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

namespace MaisO51
noncomputable section

open Set Polynomial

theorem level_bounds {p : Parameters} {m : ℝ} (hp : Admissible p) (hm : Selected p m) :
    qVal p.S / 3 < (1+p.I)*qVal p.S/3 - m ∧
    p.I*vVal p.S < qVal p.S/3 + p.I*vVal p.S - m := by
  have hv := (vVal_bounds hp.1.1 hp.1.2.1).2
  obtain ⟨ha,hb⟩ := axis_benchmarks hp
  constructor
  · linarith [hm.1, mul_lt_mul_of_pos_left hv hp.1.2.2]
  · linarith [hm.1]

theorem relaxed_level {C T B A L : ℝ}
    (hz : C*T^2 - T*B + A + 2*L = 0) (ht : 2*C*T - B = 0) :
    A + 2*L - C*T^2 = 0 ∧ B - 2*C*T = 0 := by
  constructor
  · linear_combination hz - T*ht
  · linear_combination -ht

/-- Only the quadratic coefficient must survive, even at T = -x. -/
theorem finite_bias (a b c d : ℂ) (hb : b ≠ 0) :
    {x : ℂ | a*x^3+b*x^2+c*x+d = 0}.Finite := by
  let f : Polynomial ℂ := C a*X^3+C b*X^2+C c*X+C d
  have hf : f ≠ 0 := by
    intro he
    have h (x : ℂ) : a*x^3+b*x^2+c*x+d = 0 := by
      simpa [f] using congrArg (eval x) he
    apply hb
    linear_combination (h 1)/2 + (h (-1))/2 - h 0
  apply (finite_setOf_isRoot hf).subset
  intro x hx
  change a*x^3+b*x^2+c*x+d = 0 at hx
  change eval x f = 0
  simpa [f] using hx

theorem common_fiber {s : ℂ} (hs : s ≠ 0) (ht : s ≠ 1) (x T : ℂ) :
    {h : ℂ | (1-s)*(x-T)+1+s-2*h+s*(1-s)*h^2+
      (1-s)^2*(x+T)*h^3/(3*x^2) = 0}.Finite := by
  apply (finite_bias ((1-s)^2*(x+T)/(3*x^2)) (s*(1-s)) (-2)
    ((1-s)*(x-T)+1+s) (mul_ne_zero hs (sub_ne_zero.mpr ht.symm))).subset
  intro h he
  simp only [mem_setOf_eq] at *
  rw [div_mul_eq_mul_div]
  linear_combination he

theorem mixed_fiber {s : ℂ} (ht : s ≠ 1) (c d : ℂ) :
    {k : ℂ | (1-s)*k^2+c*k+d = 0}.Finite := by
  simpa using finite_bias 0 (1-s) c d (sub_ne_zero.mpr ht.symm)

inductive UnaryTests : Set ℂ → Prop
  | zero (f : Polynomial ℂ) : UnaryTests {x | eval x f = 0}
  | neg {A} : UnaryTests A → UnaryTests Aᶜ
  | both {A B} : UnaryTests A → UnaryTests B → UnaryTests (A ∩ B)

theorem finite_or_cofinite {A : Set ℂ} (h : UnaryTests A) :
    A.Finite ∨ Aᶜ.Finite := by
  induction h with
  | zero f =>
    by_cases hf : f = 0
    · right
      simp [hf]
    · exact .inl (finite_setOf_isRoot hf)
  | neg _ ih => simpa only [compl_compl] using ih.symm
  | both _ _ ih jh =>
    rcases ih with ha | ha
    · exact .inl (ha.subset inter_subset_left)
    rcases jh with hb | hb
    · exact .inl (hb.subset inter_subset_right)
    right
    rw [compl_inter]
    exact ha.union hb

theorem projection_finite {A : Set ℂ} (h : UnaryTests A)
    (noEscape : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℂ) ∈ A) : A.Finite := by
  rcases finite_or_cofinite h with ha | ha
  · exact ha
  exfalso
  apply noEscape
  have hf := ha.preimage (Nat.cast_injective (R := ℂ)).injOn
  obtain ⟨N,hN⟩ := hf.bddAbove
  refine ⟨N+1,fun n hn => ?_⟩
  by_contra he
  exact (Nat.not_succ_le_self N) (hn.trans (hN (show n ∈ (Nat.cast : ℕ → ℂ) ⁻¹' Aᶜ from he)))

/-- The cleared locus may contain an entire component over zero. -/
theorem isolated_over_ratio {X : Type} [TopologicalSpace X] [T1Space X]
    (Z : Set X) (r : X → ℂ) (hr : Continuous r) (x : X) (hx : x ∈ Z)
    (_hn : r x ≠ 0) (hp : ((r '' Z) \ {0}).Finite)
    (hf : {y ∈ Z | r y = r x}.Finite) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ Z = {x} := by
  have h : (r '' Z).Finite := (hp.insert 0).subset (by
    intro y hy
    by_cases e : y = 0
    · exact .inl e
    · exact .inr ⟨hy,e⟩)
  let A := (r '' Z) \ {r x}
  let B := {y ∈ Z | r y = r x} \ {x}
  have ha : IsClosed A := (h.diff).isClosed
  have hb : IsClosed B := (hf.diff).isClosed
  have hu : x ∈ (r ⁻¹' Aᶜ) ∩ Bᶜ := ⟨fun e => e.2 rfl,fun e => e.2 rfl⟩
  refine ⟨_,(ha.isOpen_compl.preimage hr).inter hb.isOpen_compl,hu,?_⟩
  ext y
  constructor
  · rintro ⟨⟨h₁,h₂⟩,hy⟩
    have he : r y = r x := by
      by_contra e
      exact h₁ ⟨⟨y,hy,rfl⟩,e⟩
    by_contra e
    exact h₂ ⟨⟨hy,he⟩,e⟩
  · rintro rfl
    exact ⟨hu,hx⟩

open MeasureTheory Filter Topology

def normalizedOutput (x h : ℝ) (z : ℝ × ℝ) : ℝ := relu (x*z.1-z.2+1-h)

def rowA (S x h : ℝ) := ∫ z, normalizedOutput x h z ^ 2 ∂jointLaw S

def rowB (S x h : ℝ) := ∫ z, 2*z.1*normalizedOutput x h z ∂jointLaw S

theorem scaled_row {S T : ℝ} (hs : 0 < S) (ht : S < 1) (hu : 0 < T) (x h : ℝ) :
    T^2 * scalarLoss S (x/T) (-1/T) ((1-h)/T) =
      qVal S/3*T^2 - T*rowB S x h + rowA S x h := by
  letI := inputLaw_probability hs ht
  have e : (∫ z, z.1^2 ∂jointLaw S) = qVal S/3 := by
    rw [joint_condition_first hs ht (by fun_prop)]
    simpa using input_second_moment hs ht
  have f := joint_integrable hs ht (f := fun z => z.1^2) (by fun_prop)
  have g := joint_integrable hs ht (f := fun z => 2*z.1*normalizedOutput x h z)
    (by unfold normalizedOutput relu; fun_prop)
  have a := joint_integrable hs ht (f := fun z => normalizedOutput x h z ^ 2)
    (by unfold normalizedOutput relu; fun_prop)
  unfold scalarLoss rowA rowB
  rw [← e, mul_comm _ (T^2), ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (f.const_mul _) (g.const_mul _),
    ← integral_add ((f.const_mul (T^2)).sub' (g.const_mul T)) a]
  apply integral_congr_ae
  filter_upwards with z
  have hmax : T * relu (x/T*z.1 + -1/T*z.2 + (1-h)/T) = normalizedOutput x h z := by
    unfold relu normalizedOutput
    unfold relu
    rw [mul_max_of_nonneg _ _ hu.le,mul_zero]
    congr 1
    field_simp
    ring
  rw [← hmax]
  ring

def scalePoint (r h k T : ℝ) : Config :=
  chartMap ⟨-1,r/T,1/T,(1-h)/T,(1-k)/T⟩

theorem scale_identity {p : Parameters} (hp : Admissible p) {r T : ℝ}
    (hr : 0 < r) (ht : 0 < T) (h k m : ℝ) :
    T^2 * (loss p (scalePoint r h k T) - m) =
    ((1+p.I)*qVal p.S/3-m)*T^2 -
    T*(rowB p.S r h + p.I*rowB p.S (1/r) k) +
    (rowA p.S r h + p.I*rowA p.S (1/r) k) + 2*p.lam := by
  let y : SignedPoint := ⟨-1,r/T,1/T,(1-h)/T,(1-k)/T⟩
  have hv : ChartValid y := ⟨Or.inl rfl,div_pos hr ht,one_div_pos.mpr ht⟩
  have e : (1/T)^2/(r/T) = 1/r/T := by field_simp; ring
  have u : -1*(1/T) = -1/T := by ring
  unfold scalePoint
  rw [loss_scalar p hp.1.1 hp.1.2.1, (chart_signals y hv).1, (chart_signals y hv).2,
    chart_cross y hv]
  simp only [y,e,u,chartMap]
  have a := scaled_row hp.1.1 hp.1.2.1 ht r h
  have b := scaled_row hp.1.1 hp.1.2.1 ht (1/r) k
  have v : T^2*(r/T)*(1/r/T) = 1 := by field_simp; ring
  linear_combination a + p.I*b + 2*p.lam*v

theorem scale_stationary {p : Parameters} (hp : Admissible p) {r T : ℝ}
    (hr : 0 < r) (ht : 0 < T) (h k : ℝ) (hw : Winner p (scalePoint r h k T)) :
    let m := loss p (scalePoint r h k T)
    let C := (1+p.I)*qVal p.S/3-m
    rowA p.S r h + p.I*rowA p.S (1/r) k + 2*p.lam - C*T^2 = 0 ∧
    rowB p.S r h + p.I*rowB p.S (1/r) k - 2*C*T = 0 := by
  let m := loss p (scalePoint r h k T)
  let C := (1+p.I)*qVal p.S/3-m
  let A := rowA p.S r h + p.I*rowA p.S (1/r) k
  let B := rowB p.S r h + p.I*rowB p.S (1/r) k
  let f := fun t : ℝ => C*t^2 - t*B + A + 2*p.lam
  have e (t : ℝ) (hu : 0 < t) : f t = t^2*(loss p (scalePoint r h k t)-m) :=
    (scale_identity hp hr hu h k m).symm
  have z : f T = 0 := by rw [e T ht]; simp [m]
  have hl : IsLocalMin f T := by
    filter_upwards [lt_mem_nhds ht] with t hu
    change f T ≤ f t
    rw [z,e t hu]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hw _))
  have hd : HasDerivAt f (2*C*T-B) T := by
    unfold f
    convert ((((hasDerivAt_id' T).pow 2).const_mul C).sub
      ((hasDerivAt_id' T).mul_const B) |>.add_const A |>.add_const (2*p.lam)) using 1
    ring
  exact relaxed_level z (hd.deriv.symm.trans hl.deriv_eq_zero)

theorem winner_scale_coordinates {p : Parameters} (hp : Admissible p)
    {z : Config} (hz : Representative p z) :
    ∃ r T h k : ℝ, 0 < r ∧ 0 < T ∧ scalePoint r h k T = z := by
  have hn := winner_sign hp hz.1 hz.2.1
  have ht := neg_pos.mpr hn
  let t := -(z.w₁*z.w₂)
  have h : 0 < t := ht
  have ha := sq_pos_of_pos hz.2.2
  refine ⟨z.w₁^2/t,1/t,1-z.b₁/t,1-z.b₂/t,div_pos ha h,one_div_pos.mpr h,?_⟩
  apply Eq.trans _ (map_after_coords z hz.2.2)
  unfold scalePoint chartCoords
  rw [if_pos hn,abs_of_neg hn]
  apply congrArg chartMap
  change SignedPoint.mk (-1) _ _ _ _ = SignedPoint.mk (-1) _ t _ _
  congr 1 <;> field_simp

#print axioms level_bounds
#print axioms relaxed_level
#print axioms finite_bias
#print axioms common_fiber
#print axioms mixed_fiber
#print axioms UnaryTests
#print axioms finite_or_cofinite
#print axioms projection_finite
#print axioms isolated_over_ratio
#print axioms normalizedOutput
#print axioms rowA
#print axioms rowB
#print axioms scaled_row
#print axioms scalePoint
#print axioms scale_identity
#print axioms scale_stationary
#print axioms winner_scale_coordinates

end
end MaisO51
