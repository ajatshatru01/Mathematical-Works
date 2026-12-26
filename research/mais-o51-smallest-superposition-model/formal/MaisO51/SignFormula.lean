import MaisO51.FormulaSigns
import MaisO51.FiniteProjection

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {n : ℕ}

theorem formula_by_signs (P : Env n → Prop) (E : Set ↥(termRing n)) (hf : E.Finite)
    (hp : ∀ x y, Agree E (atEnv x) (atEnv y) → P x → P y) : HasFormula P := by
  classical
  letI := hf.fintype
  let tag (x : Env n) (i : E) : Bool × Bool :=
    (decide (atEnv x i.val < 0),decide (0 < atEnv x i.val))
  let W := tag '' {x | P x}
  have eq (x y : Env n) : tag x = tag y ↔ Agree E (atEnv x) (atEnv y) := by
    constructor
    · intro h c hc
      have e := congrFun h (⟨c,hc⟩ : E)
      simpa [tag,SignMatch] using e
    · intro h
      funext i
      simpa [tag,SignMatch] using h i.val i.property
  have fiber (x : Env n) : HasFormula (fun y => tag y = tag x) := by
    have f := finite_boolean E hf (fun c y => ¬ SignMatch (atEnv y c) (atEnv x c))
      (fun c _ => formula_not (formula_sign c _))
    apply formula_change (formula_not f)
    intro y
    rw [eq]
    simp [Agree]
  have fw : HasFormula (fun y => ∃ a ∈ W, tag y = a) := by
    apply finite_boolean W (Set.toFinite W) (fun a y => tag y = a)
    rintro _ ⟨x,_,rfl⟩
    exact fiber x
  apply formula_change fw
  intro y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
    exact hp x y ((eq x y).mp he.symm) hx
  · exact fun h => ⟨_,⟨y,h,rfl⟩,rfl⟩

def chart (t : ℝ) := t / (1-t^2)

theorem chart_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]

theorem chart_onto (v : ℝ) : ∃ t ∈ Ioo (-1 : ℝ) 1, chart t = v := by
  let f := fun t : ℝ => t-v*(1-t^2)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨t,h,e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f (-1)) (f 1) by norm_num [f])
  have ht : t ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩ <;> intro he <;>
      subst t <;> norm_num [f] at e
  exact ⟨t,ht,(div_eq_iff (chart_pos ht).ne').mpr (sub_eq_zero.mp e)⟩

#print axioms formula_by_signs
#print axioms chart
#print axioms chart_pos
#print axioms chart_onto

end
end MaisO51
