import MaisO51.OrderedCharts
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Polynomial.Roots
namespace MaisO51
noncomputable section

open Filter Polynomial

abbrev SeqField := Germ (hyperfilter ℕ : Filter ℕ) ℂ

def seqConst : ℂ →+* SeqField where
  toFun c := (c : SeqField)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def seqVal (f : ℕ → ℂ) : SeqField := ↑f

theorem seq_eval (f : ℕ → ℂ) (p : ℂ[X]) :
    eval₂RingHom seqConst (seqVal f) p = seqVal (fun n => eval (f n) p) := by
  let g : ℂ[X] →+* SeqField :=
    { toFun := fun p => seqVal (fun n => eval (f n) p)
      map_zero' := by simp only [eval_zero]; rfl
      map_one' := by simp only [eval_one]; rfl
      map_add' := by intros; simp only [eval_add]; rfl
      map_mul' := by intros; simp only [eval_mul]; rfl }
  suffices he : eval₂RingHom seqConst (seqVal f) = g from congrArg (fun k : ℂ[X] →+* SeqField => k p) he
  ext c
  · simp [g,eval₂RingHom,seqConst,seqVal]
    rfl
  · simp [g,eval₂RingHom,seqVal]

theorem seq_trans (f : ℕ → ℂ) (hf : Function.Injective f)
    (p : ℂ[X]) (hp : p ≠ 0) : eval₂RingHom seqConst (seqVal f) p ≠ 0 := by
  rw [seq_eval]
  intro he
  have hh : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), eval (f n) p = 0 :=
    Germ.coe_eq.mp (show seqVal _ = seqVal (fun _ => 0) from he)
  have hn : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), eval (f n) p ≠ 0 := by
    apply hyperfilter_le_cofinite
    change Set.Finite {n | ¬ eval (f n) p ≠ 0}
    simp only [not_not]
    exact (finite_setOf_isRoot hp).preimage hf.injOn
  obtain ⟨n,a,b⟩ := (hh.and hn).exists
  exact b a

theorem seq_pole (f : ℕ → ℂ) (hf : Function.Injective f) :
    ∃ V : ValuationSubring SeqField,
      (∀ c : ℂ, c ≠ 0 → V.valuation (seqConst c) = 1) ∧ 1 < V.valuation (seqVal f) := by
  let I := RingHom.ker (evalRingHom (0 : ℂ))
  letI : I.IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime I
  let g := eval₂RingHom seqConst (seqVal (fun n => (f n)⁻¹))
  have hu (y : I.primeCompl) : IsUnit (g y.val) := by
    apply isUnit_iff_ne_zero.mpr
    apply seq_trans _ (inv_injective.comp hf)
    intro he
    exact y.property (he.symm ▸ I.zero_mem)
  let j : R →+* SeqField := IsLocalization.lift hu
  obtain ⟨V,hV,hj⟩ := IsLocalRing.exists_factor_valuationRing j
  let k := j.codRestrict V.toSubring hV
  let a := algebraMap ℂ[X] R
  have e (p : ℂ[X]) : (k (a p) : SeqField) = g p := IsLocalization.lift_eq hu p
  refine ⟨V,?_,?_⟩
  · intro c hc
    have hv : IsUnit (k (a (C c))) := ((isUnit_iff_ne_zero.mpr hc).map C).map (k.comp a)
    have eq := (V.valuation_eq_one_iff _).mp hv
    rw [e] at eq
    simpa [g,eval₂RingHom] using eq
  · have hn : ¬ IsUnit (a X) := by
      apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R I X).mpr
      change eval (0 : ℂ) X = 0
      simp
    have hl : V.valuation (k (a X)) < 1 :=
      (V.valuation_le_one _).lt_of_ne fun eq => hn (IsUnit.of_map k _ ((V.valuation_eq_one_iff _).mpr eq))
    rw [e] at hl
    have hx : g X = (seqVal f)⁻¹ := by simp [g,eval₂RingHom]; rfl
    rw [hx,map_inv₀,inv_lt_one_iff₀] at hl
    refine hl.resolve_left ?_
    have h0 := seq_trans f hf X X_ne_zero
    simp [eval₂RingHom] at h0
    exact not_le.mpr (V.valuation.pos_iff.mpr h0)

#print axioms SeqField
#print axioms seqConst
#print axioms seqVal
#print axioms seq_eval
#print axioms seq_trans
#print axioms seq_pole

end
end MaisO51
