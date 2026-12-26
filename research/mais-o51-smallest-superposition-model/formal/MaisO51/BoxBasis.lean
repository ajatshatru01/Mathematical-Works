import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MaisO51
noncomputable section
open Set


abbrev BoxVector (K : Type) := Fin 9 → K

def boxLinear (f : BoxVector ℝ → ℝ) : Prop :=
  (∀ u v, f (u+v) = f u + f v) ∧ (∀ (c : ℝ) u, f (c • u) = c * f u)

def boxBlend (t : ℝ) (v : Fin 9 → BoxVector ℝ) : BoxVector ℝ :=
  ((1-t)^8 * t^0) • (v 0) +
    ((1-t)^7 * t^1) • (v 1) +
    ((1-t)^6 * t^2) • (v 2) +
    ((1-t)^5 * t^3) • (v 3) +
    ((1-t)^4 * t^4) • (v 4) +
    ((1-t)^3 * t^5) • (v 5) +
    ((1-t)^2 * t^6) • (v 6) +
    ((1-t)^1 * t^7) • (v 7) +
    ((1-t)^0 * t^8) • (v 8)

theorem boxBlend_pos {f : BoxVector ℝ → ℝ} (hf : boxLinear f)
    {v : Fin 9 → BoxVector ℝ} (hv : ∀ i, 0 < f (v i))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 < f (boxBlend t v) := by
  simp only [boxBlend,hf.1,hf.2]
  have ht0 := ht.1
  have ht1 := sub_nonneg.mpr ht.2
  have h0 := hv 0
  have h1 := hv 1
  have h2 := hv 2
  have h3 := hv 3
  have h4 := hv 4
  have h5 := hv 5
  have h6 := hv 6
  have h7 := hv 7
  have h8 := hv 8
  rcases ht0.eq_or_lt with e|e
  · subst t
    norm_num
    exact h0
  · positivity

def boxCast (v : BoxVector ℤ) : BoxVector ℝ := fun i => (v i : ℝ)

def boxPowers (x : ℝ) : BoxVector ℝ := fun i => x^i.val

def BoxTest (v : Fin 9 → BoxVector ℤ) (x : ℝ) : Prop :=
  ∀ f : BoxVector ℝ → ℝ, boxLinear f → (∀ i, 0 < f (boxCast (v i))) → 0 < f (boxPowers x)

theorem box_test_of_blend (v : Fin 9 → BoxVector ℤ) (x : ℝ) {t D : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hD : 0 < D)
    (he : boxBlend t (fun i => boxCast (v i)) = D • boxPowers x) : BoxTest v x := by
  intro f hf hp
  have h := boxBlend_pos (v:=fun i => boxCast (v i)) hf hp ht
  rw [he,hf.2] at h
  exact pos_of_mul_pos_right h hD.le

abbrev BoxTerm := ℤ × Fin 9 × Fin 9 × Fin 9

def boxEval {K : Type} [CommRing K] (p : List BoxTerm) (x y z : BoxVector K) : K :=
  p.foldr (fun t a => t.1 * x t.2.1 * y t.2.2.1 * z t.2.2.2 + a) 0

theorem box_linear (p : List BoxTerm) (x y z : BoxVector ℝ) :
    boxLinear (fun u => boxEval p u y z) ∧ boxLinear (fun u => boxEval p x u z) ∧
    boxLinear (fun u => boxEval p x y u) := by
  induction p with
  | nil => simp [boxLinear,boxEval]
  | cons a p ih =>
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := ih
    simp only [boxLinear,boxEval,List.foldr_cons,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> intros <;>
      simp only [h₁,h₂,h₃,h₄,h₅,h₆] <;> ring

theorem box_cast (p : List BoxTerm) (x y z : BoxVector ℤ) :
    boxEval p (boxCast x) (boxCast y) (boxCast z) = (boxEval p x y z : ℤ) := by
  induction p with
  | nil => simp [boxEval]
  | cons a p ih =>
    simp only [boxEval,List.foldr_cons,boxCast,Int.cast_add,Int.cast_mul,Int.cast_id] at *
    rw [ih]

def boxCheck (p : List BoxTerm) (a b c : Fin 9 → BoxVector ℤ) : Bool :=
  (List.finRange 9).all fun i => (List.finRange 9).all fun j =>
    (List.finRange 9).all fun k => decide (0 < boxEval p (a i) (b j) (c k))

theorem box_sound {p : List BoxTerm} {a b c : Fin 9 → BoxVector ℤ} {x y z : ℝ}
    (ha : BoxTest a x) (hb : BoxTest b y) (hc : BoxTest c z)
    (h : boxCheck p a b c = true) :
    0 < boxEval p (boxPowers x) (boxPowers y) (boxPowers z) := by
  simp [boxCheck,List.all_eq_true] at h
  apply ha _ (box_linear p (boxPowers x) _ _).1
  intro i
  apply hb _ (box_linear p _ (boxPowers y) _).2.1
  intro j
  apply hc _ (box_linear p _ _ (boxPowers z)).2.2
  intro k
  rw [box_cast]
  exact_mod_cast h i j k

#print axioms BoxVector
#print axioms boxLinear
#print axioms boxBlend
#print axioms boxBlend_pos
#print axioms boxCast
#print axioms boxPowers
#print axioms BoxTest
#print axioms box_test_of_blend
#print axioms BoxTerm
#print axioms boxEval
#print axioms box_linear
#print axioms box_cast
#print axioms boxCheck
#print axioms box_sound

end
end MaisO51
