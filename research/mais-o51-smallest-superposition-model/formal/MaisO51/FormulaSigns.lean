import MaisO51.Exact
import MaisO51.ProjectionData

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


abbrev Env (n : ℕ) := Fin n → ℝ

def termRing (n : ℕ) : Subring (Env n → ℝ) where
  carrier := {f | ∃ t : Term n, ∀ x, evalTerm x t = f x}
  zero_mem' := ⟨.int (0,0),by simp [evalTerm,intReal]⟩
  one_mem' := ⟨.int (1,0),by simp [evalTerm,intReal]⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨.plus a b,by simp [evalTerm,ha,hb]⟩
  mul_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨.times a b,by simp [evalTerm,ha,hb]⟩
  neg_mem' := by
    rintro f ⟨a,ha⟩
    exact ⟨.times (.int (0,1)) a,by simp [evalTerm,intReal,ha]⟩

variable {n : ℕ} {P Q : Env n → Prop}

def atEnv (x : Env n) : ↥(termRing n) →+* ℝ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem formula_change (h : HasFormula P) (e : ∀ x, P x ↔ Q x) : HasFormula Q := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun x => (hf x).trans (e x)⟩

theorem formula_and (h : HasFormula P) (k : HasFormula Q) :
    HasFormula (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨.both f g,fun x => and_congr (hf x) (hg x)⟩

theorem formula_not (h : HasFormula P) : HasFormula (fun x => ¬ P x) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.neg f,fun x => not_congr (hf x)⟩

theorem formula_or (h : HasFormula P) (k : HasFormula Q) :
    HasFormula (fun x => P x ∨ Q x) :=
  formula_change (formula_not (formula_and (formula_not h) (formula_not k))) (by tauto)

theorem formula_const (n : ℕ) (c : Prop) : HasFormula (n:=n) (fun _ => c) := by
  have ht : HasFormula (n:=n) (fun _ => True) :=
    ⟨.le (.int (0,0)) (.int (0,0)),by simp [Holds]⟩
  by_cases h : c
  · exact formula_change ht (by simp [h])
  · exact formula_change (formula_not ht) (by simp [h])

theorem formula_iff_const (h : HasFormula P) (c : Prop) :
    HasFormula (fun x => P x ↔ c) := by
  by_cases hc : c
  · exact formula_change h (by simp [hc])
  · exact formula_change (formula_not h) (by simp [hc])

theorem formula_sign (f : termRing n) (a : ℝ) :
    HasFormula (fun x => SignMatch (atEnv x f) a) := by
  obtain ⟨t,ht⟩ := f.property
  have hl : HasFormula (fun x => atEnv x f < 0) := by
    refine ⟨.neg (.le (.int (0,0)) t),fun x => ?_⟩
    simp [Holds,evalTerm,intReal,ht,atEnv]
  have hr : HasFormula (fun x => 0 < atEnv x f) := by
    refine ⟨.neg (.le t (.int (0,0))),fun x => ?_⟩
    simp [Holds,evalTerm,intReal,ht,atEnv]
  exact formula_and (formula_iff_const hl (a < 0)) (formula_iff_const hr (0 < a))

theorem finite_boolean {ι : Type} (s : Set ι) (hs : s.Finite) (Q : ι → Env n → Prop)
    (h : ∀ i ∈ s, HasFormula (Q i)) : HasFormula (fun x => ∃ i ∈ s, Q i x) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => simpa using formula_const n False
  | @insert a s _ _ ih =>
    simpa only [Set.exists_mem_insert] using
      formula_or (h a (Or.inl rfl)) (ih fun i hi => h i (Or.inr hi))

#print axioms Env
#print axioms termRing
#print axioms atEnv
#print axioms formula_change
#print axioms formula_and
#print axioms formula_not
#print axioms formula_or
#print axioms formula_const
#print axioms formula_iff_const
#print axioms formula_sign
#print axioms finite_boolean

end
end MaisO51
