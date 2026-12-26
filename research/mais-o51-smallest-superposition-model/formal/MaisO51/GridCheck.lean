import MaisO51.PackedBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

structure GridSpan where
  lo : ℕ
  hi : ℕ
  den : ℕ

def unitSpan : GridSpan := ⟨0,1,1⟩

def inSpan (s : GridSpan) (x : ℝ) :=
  0 < s.den ∧ s.lo < s.hi ∧ (s.lo:ℝ) ≤ s.den*x ∧ s.den*x ≤ s.hi

def firstSpan (s : GridSpan) : GridSpan := ⟨2*s.lo,s.lo+s.hi,2*s.den⟩
def lastSpan (s : GridSpan) : GridSpan := ⟨s.lo+s.hi,2*s.hi,2*s.den⟩
def spanGrid (s : GridSpan) := boxMatrix s.lo s.hi s.den

theorem unit_span {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : inSpan unitSpan x := by
  simpa [unitSpan,inSpan] using h

theorem split_span {x : ℝ} {s : GridSpan} (h : inSpan s x) :
    inSpan (firstSpan s) x ∨ inSpan (lastSpan s) x := by
  obtain ⟨a,b,c,d⟩ := h
  rcases le_total (2*s.den*x) ((s.lo:ℝ)+s.hi) with e|e
  · left
    simp only [inSpan,firstSpan,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    exact ⟨by omega,by omega,by linarith,e⟩
  · right
    simp only [inSpan,lastSpan,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
    exact ⟨by omega,by omega,e,by linarith⟩

theorem span_grid {x : ℝ} {s : GridSpan} (h : inSpan s x) : BoxTest (spanGrid s) x := by
  obtain ⟨a,b,c,d⟩ := h
  apply box_matrix_test
  · exact_mod_cast a
  · exact_mod_cast b
  · simpa using c
  · simpa using d

def spanInside (s r : GridSpan) :=
  decide (0 < r.den ∧ r.lo*s.den ≤ s.lo*r.den ∧ s.hi*r.den ≤ r.hi*s.den)

def inTarget (r : GridSpan) (x : ℝ) := x ∈ Icc ((r.lo:ℝ)/r.den) (r.hi/r.den)

theorem inside_span {s r : GridSpan} {x : ℝ} (hs : inSpan s x) (he : spanInside s r = true) :
    inTarget r x := by
  simp only [spanInside,decide_eq_true_eq] at he
  have hd : (0:ℝ) < s.den := by exact_mod_cast hs.1
  have hr : (0:ℝ) < r.den := by exact_mod_cast he.1
  constructor
  · apply (div_le_iff₀ hr).mpr
    apply le_of_mul_le_mul_left _ hd
    have e : (r.lo:ℝ)*s.den ≤ s.lo*r.den := by exact_mod_cast he.2.1
    linarith only [e,mul_le_mul_of_nonneg_right hs.2.2.1 hr.le]
  · apply (le_div_iff₀ hr).mpr
    apply le_of_mul_le_mul_left _ hd
    have e : (s.hi:ℝ)*r.den ≤ r.hi*s.den := by exact_mod_cast he.2.2
    linarith only [e,mul_le_mul_of_nonneg_right hs.2.2.2 hr.le]

inductive GridProof where
  | pos
  | keep
  | sx (l r : GridProof)
  | sy (l r : GridProof)
  | sz (l r : GridProof)

def gridCheck (b : ℕ) (p : List BoxTerm) (u v w : GridSpan) :
    GridProof → GridSpan → GridSpan → GridSpan → Bool
  | .pos, x, y, z => packedBox b p (spanGrid x) (spanGrid y) (spanGrid z)
  | .keep, x, y, z => spanInside x u && spanInside y v && spanInside z w
  | .sx l r, x, y, z => gridCheck b p u v w l (firstSpan x) y z && gridCheck b p u v w r (lastSpan x) y z
  | .sy l r, x, y, z => gridCheck b p u v w l x (firstSpan y) z && gridCheck b p u v w r x (lastSpan y) z
  | .sz l r, x, y, z => gridCheck b p u v w l x y (firstSpan z) && gridCheck b p u v w r x y (lastSpan z)

theorem grid_valid {b : ℕ} {p : List BoxTerm} {u v w X Y Z : GridSpan}
    {t : GridProof} {x y z : ℝ} (hx : inSpan X x) (hy : inSpan Y y) (hz : inSpan Z z)
    (he : gridCheck b p u v w t X Y Z = true) :
    0 < boxEval p (boxPowers x) (boxPowers y) (boxPowers z) ∨
      inTarget u x ∧ inTarget v y ∧ inTarget w z := by
  induction t generalizing X Y Z with
  | pos =>
    rw [gridCheck] at he
    exact Or.inl (box_sound (span_grid hx) (span_grid hy) (span_grid hz) (packed_valid he))
  | keep =>
    simp only [gridCheck,Bool.and_eq_true] at he
    exact Or.inr ⟨inside_span hx he.1.1,inside_span hy he.1.2,inside_span hz he.2⟩
  | sx l r ih jh =>
    rw [gridCheck,Bool.and_eq_true] at he
    rcases split_span hx with h|h
    · exact ih h hy hz he.1
    · exact jh h hy hz he.2
  | sy l r ih jh =>
    rw [gridCheck,Bool.and_eq_true] at he
    rcases split_span hy with h|h
    · exact ih hx h hz he.1
    · exact jh hx h hz he.2
  | sz l r ih jh =>
    rw [gridCheck,Bool.and_eq_true] at he
    rcases split_span hz with h|h
    · exact ih hx hy h he.1
    · exact jh hx hy h he.2

#print axioms GridSpan
#print axioms unitSpan
#print axioms inSpan
#print axioms firstSpan
#print axioms lastSpan
#print axioms spanGrid
#print axioms unit_span
#print axioms split_span
#print axioms span_grid
#print axioms spanInside
#print axioms inTarget
#print axioms inside_span
#print axioms GridProof
#print axioms gridCheck
#print axioms grid_valid

end
end MaisO51
