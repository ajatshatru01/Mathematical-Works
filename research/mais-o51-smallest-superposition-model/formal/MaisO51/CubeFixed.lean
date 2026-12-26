import MaisO51.CubeBounds

namespace MaisO51
noncomputable section
open Set Metric NNReal

variable {n : ℕ}

def cubeStep (p : Fin n → CubePoly n) (D : Fin n → ℕ) (x : CubeSpace n) : CubeSpace n :=
  fun i => cubeEval (p i) x / D i

def cubeCheck (p : Fin n → CubePoly n) (D : Fin n → ℕ) :=
  decide (∀ i, 2*cubeCost (p i) < D i)

theorem cube_reject_identity : cubeCheck (n := 1) (fun _ => [(1,[0])]) (fun _ => 1) = false := by
  decide

theorem cube_unique {p : Fin n → CubePoly n} {D : Fin n → ℕ} (ok : cubeCheck p D = true) :
    ∃! x, inCube x ∧ cubeStep p D x = x := by
  have h : ∀ i, 2*(cubeCost (p i):ℝ) < D i := by
    have ht : ∀ i, 2*cubeCost (p i) < D i := of_decide_eq_true ok
    exact_mod_cast ht
  have hd (i : Fin n) : (0:ℝ) < D i := lt_of_le_of_lt (by positivity) (h i)
  let s : Set (CubeSpace n) := {x | inCube x}
  have self : MapsTo (cubeStep p D) s s := by
    intro x hx i
    unfold cubeStep
    rw [abs_div,abs_of_pos (hd i),div_le_iff₀ (hd i)]
    exact (cube_bounds hx hx (p i)).1.trans (by linarith [h i,Nat.cast_nonneg (α := ℝ) (cubeCost (p i))])
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have lip : LipschitzOnWith K (cubeStep p D) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.2 (norm_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs,Pi.sub_apply]
    unfold cubeStep
    rw [← sub_div (cubeEval (p i) x) (cubeEval (p i) y) (D i:ℝ),abs_div,abs_of_pos (hd i),div_le_iff₀ (hd i)]
    refine (cube_bounds hx hy (p i)).2.trans ?_
    have hh : (cubeCost (p i):ℝ) ≤ (1:ℝ)/2 * D i := by linarith [h i]
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg (x-y))).trans_eq
      (mul_right_comm ((1:ℝ)/2) (D i:ℝ) ‖x-y‖)
  have contr : ContractingWith K (self.restrict _ s s) := by
    refine ⟨NNReal.coe_lt_coe.mp ?_,fun a b => lip a.2 b.2⟩
    change (1:ℝ)/2 < 1
    norm_num
  have complete : IsComplete s := by
    have e : s = Icc (fun _ => (-1:ℝ)) (fun _ => 1) := by
      ext x
      change (∀ i, |x i| ≤ 1) ↔ (∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1)
      simp only [abs_le,forall_and]
    rw [e]
    exact isClosed_Icc.isComplete
  have zero : (0 : CubeSpace n) ∈ s := by intro i; simp
  obtain ⟨x,hx,hf,_⟩ := ContractingWith.exists_fixedPoint' complete self contr zero (edist_ne_top _ _)
  refine ⟨x,⟨hx,hf⟩,?_⟩
  rintro y ⟨hy,he⟩
  have e : (⟨y,hy⟩ : s) = ⟨x,hx⟩ := contr.fixedPoint_unique' (Subtype.ext he) (Subtype.ext hf)
  exact congrArg Subtype.val e

#print axioms cubeStep
#print axioms cubeCheck
#print axioms cube_reject_identity
#print axioms cube_unique

end
end MaisO51
