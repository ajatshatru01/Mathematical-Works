import MaisO51.PackedBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def multiTest {α : Type} (b : ℕ) (cmp : (α → ℕ) → Bool) : ℕ → (α → ℕ) → Bool
  | 0, _ => true
  | n+1, f => cmp (fun a => f a % b) && multiTest b cmp n (fun a => f a / b)

theorem multi_sound {α : Type} {b : ℕ} {cmp : (α → ℕ) → Bool}
    {f : Fin 9 → α → ℕ} (hb : 0 < b) (hf : ∀ i a, f i a < b) (l : List (Fin 9))
    (ht : multiTest b cmp l.length (fun a => packDigits b (fun i => f i a) l) = true) :
    ∀ i ∈ l, cmp (f i) = true := by
  induction l with
  | nil => simp
  | cons i l ih =>
    change multiTest b cmp (l.length+1)
      (fun a => f i a + b*packDigits b (fun j => f j a) l) = true at ht
    simp only [multiTest,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf i _),
      Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (hf i _),zero_add,Bool.and_eq_true] at ht
    exact List.forall_mem_cons.mpr ⟨ht.1,ih ht.2⟩

theorem multi9_sound {α : Type} {b : ℕ} {cmp : (α → ℕ) → Bool}
    {f : Fin 9 → α → ℕ} (hb : 0 < b) (hf : ∀ i a, f i a < b)
    (ht : multiTest b cmp 9 (fun a => pack9 b (fun i => f i a)) = true) :
    ∀ i, cmp (f i) = true := by
  exact fun i => multi_sound (cmp:=cmp) hb hf (List.finRange 9)
    (by simpa [pack9] using ht) i (by simp)

abbrev MatTerms := Fin 6 → List BoxTerm
abbrev MatIndex := Fin 6 × Bool

def matBound (b : ℕ) (p : MatTerms) (x y z : Fin 9 → BoxVector ℤ) :=
  (List.finRange 6).all fun i => [false,true].all fun s =>
    decide (natEval (p i) (rowBound x) (rowBound y) (rowBound z) s < b)

def matCheck (b : ℕ) (p : MatTerms) (x y z : Fin 9 → BoxVector ℤ) (cmp : (MatIndex → ℕ) → Bool) :=
  decide (0 < b) && rowsOK x && rowsOK y && rowsOK z && matBound b p x y z &&
    multiTest ((b^9)^9) (multiTest (b^9) (multiTest b cmp 9) 9) 9
      (fun a => natEval (p a.1) (packRows ((b^9)^9) x) (packRows (b^9) y) (packRows b z) a.2)

theorem mat_sound {b : ℕ} {p : MatTerms} {x y z : Fin 9 → BoxVector ℤ}
    {cmp : (MatIndex → ℕ) → Bool} (he : matCheck b p x y z cmp = true) (i j k : Fin 9) :
    cmp (fun a => natEval (p a.1) (natRow (x i)) (natRow (y j)) (natRow (z k)) a.2) = true := by
  simp only [matCheck,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hb,_⟩,_⟩,_⟩,hh⟩,ht⟩ := he
  simp [matBound,List.all_eq_true] at hh
  have h1 (i j k : Fin 9) (a : MatIndex) :
      natEval (p a.1) (natRow (x i)) (natRow (y j)) (natRow (z k)) a.2 < b := by
    apply lt_of_le_of_lt (natEval_mono _ _ (rowBound_ge x i) (rowBound_ge y j) (rowBound_ge z k))
    rcases a with ⟨w,s⟩
    cases s
    · exact (hh w).1
    · exact (hh w).2
  have h2 (i j : Fin 9) (a : MatIndex) :
      natEval (p a.1) (natRow (x i)) (natRow (y j)) (packRows b z) a.2 < b^9 := by
    rw [pack_z]
    exact pack9_lt (fun k => h1 i j k a)
  have h3 (i : Fin 9) (a : MatIndex) :
      natEval (p a.1) (natRow (x i)) (packRows (b^9) y) (packRows b z) a.2 < (b^9)^9 := by
    rw [pack_y]
    exact pack9_lt (fun j => h2 i j a)
  simp only [pack_x] at ht
  have hi := multi9_sound (by positivity) h3 ht i
  simp only [pack_y] at hi
  have hj := multi9_sound (by positivity) (h2 i) hi j
  simp only [pack_z] at hj
  exact multi9_sound hb (h1 i j) hj k

#print axioms multiTest
#print axioms multi_sound
#print axioms multi9_sound
#print axioms MatTerms
#print axioms MatIndex
#print axioms matBound
#print axioms matCheck
#print axioms mat_sound

end
end MaisO51
