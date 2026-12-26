import MaisO51.ChartTerms

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {n : ℕ}

theorem chart_boolean_formula (f : Formula (n+1)) :
    ∃ F : Set (ChartPoly n), F.Finite ∧
      ∀ (x y : Env n) (t u : ℝ), t ∈ Ioo (-1 : ℝ) 1 → u ∈ Ioo (-1 : ℝ) 1 →
        (∀ p ∈ F, SignMatch (valueAt p x t) (valueAt p y u)) →
        (Holds (Fin.cons (chart t) x) f ↔ Holds (Fin.cons (chart u) y) f) := by
  induction f with
  | le f g =>
    obtain ⟨p,hp⟩ := chart_test f g
    refine ⟨{p},finite_singleton _,fun x y t u ht hu hm => ?_⟩
    rw [hp x t ht,hp y u hu,(hm p rfl).1]
  | neg f ih =>
    obtain ⟨F,hf,h⟩ := ih
    exact ⟨F,hf,fun x y t u ht hu m => not_congr (h x y t u ht hu m)⟩
  | both f g ih jh =>
    obtain ⟨F,hf,h⟩ := ih
    obtain ⟨G,hg,k⟩ := jh
    exact ⟨F ∪ G,hf.union hg,fun x y t u ht hu m =>
      and_congr (h x y t u ht hu (fun p hp => m p (Or.inl hp)))
        (k x y t u ht hu (fun p hp => m p (Or.inr hp)))⟩

theorem eliminate_exists {P : Env (n+1) → Prop} (h : HasFormula P) :
    HasFormula (fun x : Env n => ∃ v : ℝ, P (Fin.cons v x)) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨F,hF,transfer⟩ := chart_boolean_formula f
  obtain ⟨E,hE,project⟩ := finite_projection F hF
  apply formula_by_signs _ E hE
  rintro x y ha ⟨v,hv⟩
  obtain ⟨t,ht,rfl⟩ := chart_onto v
  obtain ⟨u,_,hu⟩ := project _ _ ha t (Ioo_subset_Icc_self ht)
  have hl := hu.1.2.mp (by linarith [ht.1])
  have hr := hu.2.1.1.mp (by linarith [ht.2])
  refine ⟨chart u,(hf _).mp ?_⟩
  exact (transfer x y t u ht ⟨by linarith,by linarith⟩
    (fun p hp => hu.2.2 _ ⟨p,hp,rfl⟩)).mp ((hf _).mpr hv)

theorem eliminate_forall {P : Env (n+1) → Prop} (h : HasFormula P) :
    HasFormula (fun x : Env n => ∀ v : ℝ, P (Fin.cons v x)) :=
  formula_change (formula_not (eliminate_exists (formula_not h))) (by simp)

inductive RingSentence : ℕ → Type
  | atom {n} : Formula n → RingSentence n
  | both {n} : RingSentence n → RingSentence n → RingSentence n
  | neg {n} : RingSentence n → RingSentence n
  | someReal {n} : RingSentence (n+1) → RingSentence n
  | allReal {n} : RingSentence (n+1) → RingSentence n

def Satisfies : {k : ℕ} → RingSentence k → Env k → Prop
  | _,.atom f,x => Holds x f
  | _,.both f g,x => Satisfies f x ∧ Satisfies g x
  | _,.neg f,x => ¬ Satisfies f x
  | _,.someReal f,x => ∃ v : ℝ, Satisfies f (Fin.cons v x)
  | _,.allReal f,x => ∀ v : ℝ, Satisfies f (Fin.cons v x)

theorem quantifier_elimination (f : RingSentence n) : HasFormula (Satisfies f) := by
  induction f with
  | atom f => exact ⟨f,fun _ => Iff.rfl⟩
  | both _ _ h k => exact formula_and h k
  | neg _ h => exact formula_not h
  | someReal _ h => exact eliminate_exists h
  | allReal _ h => exact eliminate_forall h

#print axioms chart_boolean_formula
#print axioms eliminate_exists
#print axioms eliminate_forall
#print axioms RingSentence
#print axioms Satisfies
#print axioms quantifier_elimination

end
end MaisO51
