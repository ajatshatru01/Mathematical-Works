import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {a b : ℝ} {p : ℝ[X]}

def CompatibleEnds (p : ℝ[X]) (a b : ℝ) : Prop :=
  (0 ≤ p.eval a ∧ 0 ≤ p.eval b) ∨ (p.eval a ≤ 0 ∧ p.eval b ≤ 0)

def JetCompatible (p : ℝ[X]) (a b : ℝ) : Prop :=
  ∀ i : ℕ, CompatibleEnds (derivative^[i] p) a b

theorem jet_tail (h : JetCompatible p a b) : JetCompatible (derivative p) a b :=
  fun i => h (i+1)

def InteriorSign (p : ℝ[X]) (a b : ℝ) : Prop :=
  (∀ t ∈ Ioo a b, 0 < p.eval t) ∨ (∀ t ∈ Ioo a b, p.eval t < 0)

theorem thom_step (hs : InteriorSign (derivative p) a b) :
    StrictMonoOn (fun t => p.eval t) (Icc a b) ∨
    StrictAntiOn (fun t => p.eval t) (Icc a b) := by
  rcases hs with h|h
  · left
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) p.continuous.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [p.deriv]
    exact h t ht
  · right
    apply strictAntiOn_of_deriv_neg (convex_Icc a b) p.continuous.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [p.deriv]
    exact h t ht

theorem thom_inside {p : ℝ[X]} (hp : p ≠ 0) (h : JetCompatible p a b) : InteriorSign p a b := by
  by_cases hd : p.natDegree = 0
  · have hc := eq_C_of_natDegree_eq_zero hd
    have hn : p.coeff 0 ≠ 0 := by
      intro he
      rw [he,map_zero] at hc
      exact hp hc
    rw [hc]
    rcases lt_or_gt_of_ne hn with h'|h'
    · exact Or.inr fun t _ => by simpa using h'
    · exact Or.inl fun t _ => by simpa using h'
  have hn : derivative p ≠ 0 := fun he => hd (natDegree_eq_zero_of_derivative_eq_zero he)
  have hs := thom_step (thom_inside hn (jet_tail h))
  have aux (t : ℝ) (ht : t ∈ Ioo a b) :
      a ∈ Icc a b ∧ t ∈ Icc a b ∧ b ∈ Icc a b :=
    ⟨left_mem_Icc.mpr (ht.1.trans ht.2).le, Ioo_subset_Icc_self ht,
      right_mem_Icc.mpr (ht.1.trans ht.2).le⟩
  have he : CompatibleEnds p a b := h 0
  rcases he with he|he
  · left
    intro t ht
    obtain ⟨ha,ht',hb⟩ := aux t ht
    exact hs.elim (fun H => he.1.trans_lt (H ha ht' ht.1)) (fun H => he.2.trans_lt (H ht' hb ht.2))
  · right
    intro t ht
    obtain ⟨ha,ht',hb⟩ := aux t ht
    exact hs.elim (fun H => (H ht' hb ht.2).trans_le he.2) (fun H => (H ha ht' ht.1).trans_le he.1)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt hd

theorem thom_order (hd : p.natDegree ≠ 0) (h : JetCompatible (derivative p) a b) :
    StrictMonoOn (fun t => p.eval t) (Icc a b) ∨
    StrictAntiOn (fun t => p.eval t) (Icc a b) :=
  thom_step (thom_inside (fun he => hd (natDegree_eq_zero_of_derivative_eq_zero he)) h)

theorem jet_reverse (h : JetCompatible p a b) : JetCompatible p b a := by
  intro i
  rcases h i with he|he
  · exact Or.inl he.symm
  · exact Or.inr he.symm

theorem thom_unique (hp : p ≠ 0) (ha : p.eval a = 0) (hb : p.eval b = 0)
    (h : JetCompatible p a b) : a = b := by
  have hd : p.natDegree ≠ 0 := by
    intro he
    have hc := eq_C_of_natDegree_eq_zero he
    rw [hc,eval_C] at ha
    exact hp (hc.trans (by rw [ha,map_zero]))
  have aux {x y : ℝ} (hxy : x < y) (hj : JetCompatible p x y) : p.eval x ≠ p.eval y := by
    have hx := left_mem_Icc.mpr hxy.le
    have hy := right_mem_Icc.mpr hxy.le
    exact (thom_order hd (jet_tail hj)).elim (fun H => (H hx hy hxy).ne)
      (fun H => (H hx hy hxy).ne')
  exact le_antisymm (le_of_not_gt fun ht => aux ht (jet_reverse h) (hb.trans ha.symm))
    (le_of_not_gt fun ht => aux ht h (ha.trans hb.symm))

#print axioms CompatibleEnds
#print axioms JetCompatible
#print axioms jet_tail
#print axioms InteriorSign
#print axioms thom_step
#print axioms thom_inside
#print axioms thom_order
#print axioms jet_reverse
#print axioms thom_unique

end
end MaisO51
