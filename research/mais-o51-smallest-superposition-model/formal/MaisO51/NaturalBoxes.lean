import MaisO51.ThirdTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def natRow (v : BoxVector ℤ) : BoxVector ℕ := fun i => (v i).toNat

def natEval (p : List BoxTerm) (x y z : BoxVector ℕ) (sgn : Bool) : ℕ :=
  p.foldr (fun t a =>
    (if sgn then t.1.toNat else (-t.1).toNat)*x t.2.1*y t.2.2.1*z t.2.2.2+a) 0

theorem natEval_eq (p : List BoxTerm) (x y z : BoxVector ℤ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i) :
    boxEval p x y z = (natEval p (natRow x) (natRow y) (natRow z) true : ℤ) -
      (natEval p (natRow x) (natRow y) (natRow z) false : ℤ) := by
  induction p with
  | nil => simp [natEval,boxEval]
  | cons t p ih =>
    simp only [natEval,boxEval,List.foldr_cons,if_true,Bool.false_eq_true,if_false,
      Int.ofNat_add,Int.ofNat_mul,Int.cast_id] at ih ⊢
    rw [ih]
    have ea : (↑(natRow x t.2.1) : ℤ) = x t.2.1 := Int.toNat_of_nonneg (hx _)
    have eb : (↑(natRow y t.2.2.1) : ℤ) = y t.2.2.1 := Int.toNat_of_nonneg (hy _)
    have ec : (↑(natRow z t.2.2.2) : ℤ) = z t.2.2.2 := Int.toNat_of_nonneg (hz _)
    rw [ea,eb,ec]
    rcases le_total 0 t.1 with h|h
    · rw [Int.toNat_of_nonneg h,Int.toNat_of_nonpos (neg_nonpos.mpr h)]
      simp only [Int.ofNat_zero]
      ring
    · rw [Int.toNat_of_nonpos h,Int.toNat_of_nonneg (neg_nonneg.mpr h)]
      simp only [Int.ofNat_zero]
      ring

def rowsOK (a : Fin 9 → BoxVector ℤ) :=
  (List.finRange 9).all fun i => (List.finRange 9).all fun j => decide (0 ≤ a i j)

def natBoxCheck (p : List BoxTerm) (a b c : Fin 9 → BoxVector ℤ) : Bool :=
  rowsOK a && rowsOK b && rowsOK c &&
    (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
      (List.finRange 9).all fun k => decide
        (natEval p (natRow (a i)) (natRow (b j)) (natRow (c k)) false <
          natEval p (natRow (a i)) (natRow (b j)) (natRow (c k)) true)

theorem natBox_valid {p : List BoxTerm} {a b c : Fin 9 → BoxVector ℤ}
    (h : natBoxCheck p a b c = true) : boxCheck p a b c = true := by
  simp [natBoxCheck,rowsOK,List.all_eq_true] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hp⟩ := h
  simp [boxCheck,List.all_eq_true]
  intro i j k
  rw [natEval_eq _ _ _ _ (ha i) (hb j) (hc k),sub_pos]
  exact_mod_cast hp i j k

theorem natBox_reject : natBoxCheck [(1,1,0,0)] (boxMatrix 0 1 1)
    (boxMatrix 0 1 1) (boxMatrix 0 1 1) = false := by decide +kernel

theorem natBox_sample : natBoxCheck thirdTensor (boxMatrix 126 127 128)
    (boxMatrix 122 123 256) (boxMatrix 122 123 256) = true := by decide +kernel

#print axioms natRow
#print axioms natEval
#print axioms natEval_eq
#print axioms rowsOK
#print axioms natBoxCheck
#print axioms natBox_valid
#print axioms natBox_reject
#print axioms natBox_sample

end
end MaisO51
