import MaisO51.SignFormula

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {n : ℕ}

abbrev ChartPoly (n : ℕ) := Polynomial ↥(termRing n)

def valueAt (p : ChartPoly n) (x : Env n) (t : ℝ) : ℝ :=
  (specRow p (atEnv x)).eval t

theorem chart_term (f : Term (n+1)) :
    ∃ p q : ChartPoly n, ∀ (x : Env n) (t : ℝ), t ∈ Ioo (-1 : ℝ) 1 →
      0 < valueAt q x t ∧
      evalTerm (Fin.cons (chart t) x) f = valueAt p x t / valueAt q x t := by
  induction f with
  | var i =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨X,1-X^2,fun x t ht => ?_⟩
      simpa [evalTerm,valueAt,specRow,chart] using chart_pos ht
    | succ i =>
      let c : termRing n := ⟨fun x => x i, .var i, fun _ => rfl⟩
      refine ⟨C c,1,fun x t ht => ?_⟩
      simp [evalTerm,valueAt,specRow,c,atEnv]
  | int z =>
    let c : termRing n := ⟨fun _ => intReal z, .int z, fun _ => rfl⟩
    refine ⟨C c,1,fun x t ht => ?_⟩
    simp [evalTerm,valueAt,specRow,c,atEnv]
  | plus f g ih jh =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,k⟩ := jh
    refine ⟨a*d+b*c,b*d,fun x t ht => ?_⟩
    obtain ⟨hb,e⟩ := h x t ht
    obtain ⟨hd,e'⟩ := k x t ht
    rw [evalTerm,e,e',div_add_div _ _ hb.ne' hd.ne']
    simp only [valueAt,specRow,Polynomial.map_mul,Polynomial.map_add,eval_add,eval_mul] at *
    exact ⟨mul_pos hb hd,trivial⟩
  | times f g ih jh =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨c,d,k⟩ := jh
    refine ⟨a*c,b*d,fun x t ht => ?_⟩
    obtain ⟨hb,e⟩ := h x t ht
    obtain ⟨hd,e'⟩ := k x t ht
    rw [evalTerm,e,e',div_mul_div_comm]
    simp only [valueAt,specRow,Polynomial.map_mul,eval_mul] at *
    exact ⟨mul_pos hb hd,trivial⟩

theorem chart_test (f g : Term (n+1)) :
    ∃ p : ChartPoly n, ∀ (x : Env n) (t : ℝ), t ∈ Ioo (-1 : ℝ) 1 →
      (Holds (Fin.cons (chart t) x) (.le f g) ↔ ¬ valueAt p x t < 0) := by
  obtain ⟨a,b,h⟩ := chart_term f
  obtain ⟨c,d,k⟩ := chart_term g
  refine ⟨c*b-a*d,fun x t ht => ?_⟩
  obtain ⟨hb,e⟩ := h x t ht
  obtain ⟨hd,e'⟩ := k x t ht
  rw [Holds,e,e',div_le_div_iff₀ hb hd,not_lt]
  simp only [valueAt,specRow,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,sub_nonneg]

#print axioms ChartPoly
#print axioms valueAt
#print axioms chart_term
#print axioms chart_test

end
end MaisO51
