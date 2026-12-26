import MaisO51.ThomCells

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


def SignMatch (a b : ℝ) : Prop := (a < 0 ↔ b < 0) ∧ (0 < a ↔ 0 < b)

variable {a b c d : ℝ}

theorem sign_same (a : ℝ) : SignMatch a a := ⟨Iff.rfl,Iff.rfl⟩

theorem sign_symm (h : SignMatch a b) : SignMatch b a := ⟨h.1.symm,h.2.symm⟩

theorem sign_trans (h : SignMatch a b) (k : SignMatch b c) : SignMatch a c :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem sign_zero (h : SignMatch a b) : a = 0 ↔ b = 0 := by
  simp only [le_antisymm_iff, ← not_lt, h.1, h.2]

theorem sign_pos_mul (h : 0 < a*b) : SignMatch a b := by
  unfold SignMatch
  rcases mul_pos_iff.mp h with h|h <;> constructor <;> constructor <;> intro <;> linarith

theorem sign_product (h : SignMatch a b) (hn : a ≠ 0) : 0 < a*b := by
  rcases lt_or_gt_of_ne hn with he|he
  · exact mul_pos_of_neg_of_neg he (h.1.mp he)
  · exact mul_pos he (h.2.mp he)

theorem sign_weak (h : SignMatch a b) (k : SignMatch c d) (he : 0 ≤ a*c) :
    0 ≤ b*d := by
  rw [mul_nonneg_iff] at he ⊢
  simpa only [← not_lt,h.1,h.2,k.1,k.2] using he

theorem sign_match_scale (h : 0 < c) : SignMatch a (c*a) := by
  by_cases ha : a = 0
  · simp [ha,SignMatch]
  apply sign_pos_mul
  rw [← mul_assoc,mul_comm a c,mul_assoc]
  exact mul_pos h (mul_self_pos.mpr ha)

theorem boundary_lift {S T : Set ℝ[X]} {p q : ℝ[X]} {t u : ℝ}
    (hf : S.Finite) (ht : t ∈ OpenRow S t)
    (hp : (derivative p).eval t ≠ 0) (hd : derivative p ∈ S)
    (hc : DiffClosed T) (hu : u ∈ OpenRow T u)
    (hb : ∀ x ∈ WeakRow S t, x ∉ OpenRow S t →
      ∃ y ∈ WeakRow T u, SignMatch (p.eval x) (q.eval y)) :
    ∃ y ∈ OpenRow T u, SignMatch (p.eval t) (q.eval y) := by
  obtain ⟨⟨x,hx,hx',hx''⟩,⟨z,hz,hz',hz''⟩⟩ := row_extrema hf ht hp hd
  obtain ⟨l,hl,el⟩ := hb x (weak_contains hx) hx'
  obtain ⟨r,hr,er⟩ := hb z (weak_contains hz) hz'
  rw [weak_closure hc hu] at hl hr
  have low (h : p.eval t ≤ 0) : ∃ y ∈ OpenRow T u, q.eval y < 0 := by
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hl {y | q.eval y < 0}
      (isOpen_lt q.continuous continuous_const) (el.1.mp (hx''.trans_le h))
    exact ⟨y,hy',hy⟩
  have high (h : 0 ≤ p.eval t) : ∃ y ∈ OpenRow T u, 0 < q.eval y := by
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hr {y | 0 < q.eval y}
      (isOpen_lt continuous_const q.continuous) (er.2.mp (h.trans_lt hz''))
    exact ⟨y,hy',hy⟩
  rcases lt_trichotomy (p.eval t) 0 with h|h|h
  · obtain ⟨y,hy,he⟩ := low h.le
    exact ⟨y,hy,sign_pos_mul (mul_pos_of_neg_of_neg h he)⟩
  · obtain ⟨i,hi,hi'⟩ := low h.le
    obtain ⟨j,hj,hj'⟩ := high h.ge
    obtain ⟨y,hy,he⟩ := (row_connected hc hu).intermediate_value hi hj q.continuousOn
      (show (0 : ℝ) ∈ Icc (q.eval i) (q.eval j) from ⟨hi'.le,hj'.le⟩)
    exact ⟨y,hy,by change q.eval y = 0 at he; rw [h,he]; exact sign_same _⟩
  · obtain ⟨y,hy,he⟩ := high h.le
    exact ⟨y,hy,sign_pos_mul (mul_pos h he)⟩

#print axioms SignMatch
#print axioms sign_same
#print axioms sign_symm
#print axioms sign_trans
#print axioms sign_zero
#print axioms sign_pos_mul
#print axioms sign_product
#print axioms sign_weak
#print axioms sign_match_scale
#print axioms boundary_lift

end
end MaisO51
