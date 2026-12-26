import MaisO51.NaturalBoxes

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def packDigits (b : ℕ) (f : Fin 9 → ℕ) (l : List (Fin 9)) :=
  l.foldr (fun i v => f i+b*v) 0

def packTest (b : ℕ) (cmp : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, y => cmp (x%b) (y%b) && packTest b cmp n (x/b) (y/b)

theorem pack_lt {b : ℕ} {f : Fin 9 → ℕ} (hf : ∀ i, f i < b)
    (l : List (Fin 9)) : packDigits b f l < b^l.length := by
  induction l with
  | nil => simp [packDigits]
  | cons i l ih =>
    change f i + b*packDigits b f l < b^(l.length+1)
    rw [pow_succ']
    have e := Nat.mul_le_mul_left b (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at e
    have := hf i
    omega

theorem pack_sound {b : ℕ} {cmp : ℕ → ℕ → Bool} {f g : Fin 9 → ℕ}
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b) (l : List (Fin 9))
    (ht : packTest b cmp l.length (packDigits b f l) (packDigits b g l) = true) :
    ∀ i ∈ l, cmp (f i) (g i) = true := by
  have hb := Nat.zero_lt_of_lt (hf 0)
  induction l with
  | nil => simp
  | cons i l ih =>
    change packTest b cmp (l.length+1) (f i + b*packDigits b f l)
      (g i + b*packDigits b g l) = true at ht
    rw [packTest,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hf i),Nat.mod_eq_of_lt (hg i),
      Nat.add_mul_div_left _ _ hb,Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt (hf i),Nat.div_eq_of_lt (hg i),zero_add,zero_add,
      Bool.and_eq_true] at ht
    exact List.forall_mem_cons.mpr ⟨ht.1,ih ht.2⟩

def pack9 (b : ℕ) (f : Fin 9 → ℕ) := packDigits b f (List.finRange 9)

theorem pack9_lt {b : ℕ} {f : Fin 9 → ℕ} (hf : ∀ i, f i < b) : pack9 b f < b^9 := by
  simpa [pack9] using pack_lt hf (List.finRange 9)

theorem pack9_sound {b : ℕ} {cmp : ℕ → ℕ → Bool} {f g : Fin 9 → ℕ}
    (hf : ∀ i, f i < b) (hg : ∀ i, g i < b)
    (ht : packTest b cmp 9 (pack9 b f) (pack9 b g) = true) :
    ∀ i, cmp (f i) (g i) = true := by
  exact fun i => pack_sound (cmp:=cmp) hf hg (List.finRange 9)
    (by simpa [pack9] using ht) i (by simp)

def packRows (b : ℕ) (a : Fin 9 → BoxVector ℤ) : BoxVector ℕ :=
  fun j => pack9 b (fun i => natRow (a i) j)

def rowBound (a : Fin 9 → BoxVector ℤ) : BoxVector ℕ :=
  fun j => (List.finRange 9).foldr (fun i z => natRow (a i) j + z) 0

theorem rowBound_ge (a : Fin 9 → BoxVector ℤ) (i j : Fin 9) :
    natRow (a i) j ≤ rowBound a j := by
  have aux (l : List (Fin 9)) (h : i ∈ l) :
      natRow (a i) j ≤ l.foldr (fun r z => natRow (a r) j + z) 0 := by
    induction l with
    | nil => simp at h
    | cons r l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)
  exact aux _ (by simp)

theorem natEval_mono (p : List BoxTerm) (s : Bool) {x y z X Y Z : BoxVector ℕ}
    (hx : ∀ i, x i ≤ X i) (hy : ∀ i, y i ≤ Y i) (hz : ∀ i, z i ≤ Z i) :
    natEval p x y z s ≤ natEval p X Y Z s := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih =>
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (hx _)) (hy _)) (hz _)) ih

theorem pack_x (b : ℕ) (p : List BoxTerm) (a : Fin 9 → BoxVector ℤ)
    (y z : BoxVector ℕ) (s : Bool) :
    natEval p (packRows b a) y z s =
    pack9 b (fun i => natEval p (natRow (a i)) y z s) := by
  unfold packRows pack9
  generalize List.finRange 9 = l
  induction l with
  | nil =>
    induction p with
    | nil => rfl
    | cons t p ih =>
      simp [natEval,packDigits] at ih ⊢
  | cons i l ih =>
    change _ = natEval p (natRow (a i)) y z s +
      b*packDigits b (fun j => natEval p (natRow (a j)) y z s) l
    rw [← ih]
    clear ih
    induction p with
    | nil => simp [natEval]
    | cons t p ih =>
      simp only [natEval,packDigits,List.foldr_cons] at ih ⊢
      rw [ih]
      ring

theorem pack_y (b : ℕ) (p : List BoxTerm) (a : Fin 9 → BoxVector ℤ)
    (x z : BoxVector ℕ) (s : Bool) :
    natEval p x (packRows b a) z s =
    pack9 b (fun i => natEval p x (natRow (a i)) z s) := by
  unfold packRows pack9
  generalize List.finRange 9 = l
  induction l with
  | nil =>
    induction p with
    | nil => rfl
    | cons t p ih =>
      simp [natEval,packDigits] at ih ⊢
  | cons i l ih =>
    change _ = natEval p x (natRow (a i)) z s +
      b*packDigits b (fun j => natEval p x (natRow (a j)) z s) l
    rw [← ih]
    clear ih
    induction p with
    | nil => simp [natEval]
    | cons t p ih =>
      simp only [natEval,packDigits,List.foldr_cons] at ih ⊢
      rw [ih]
      ring

theorem pack_z (b : ℕ) (p : List BoxTerm) (a : Fin 9 → BoxVector ℤ)
    (x y : BoxVector ℕ) (s : Bool) :
    natEval p x y (packRows b a) s =
    pack9 b (fun i => natEval p x y (natRow (a i)) s) := by
  unfold packRows pack9
  generalize List.finRange 9 = l
  induction l with
  | nil =>
    induction p with
    | nil => rfl
    | cons t p ih =>
      simp [natEval,packDigits] at ih ⊢
  | cons i l ih =>
    change _ = natEval p x y (natRow (a i)) s +
      b*packDigits b (fun j => natEval p x y (natRow (a j)) s) l
    rw [← ih]
    clear ih
    induction p with
    | nil => simp [natEval]
    | cons t p ih =>
      simp only [natEval,packDigits,List.foldr_cons] at ih ⊢
      rw [ih]
      ring

#print axioms packDigits
#print axioms packTest
#print axioms pack_lt
#print axioms pack_sound
#print axioms pack9
#print axioms pack9_lt
#print axioms pack9_sound
#print axioms packRows
#print axioms rowBound
#print axioms rowBound_ge
#print axioms natEval_mono
#print axioms pack_x
#print axioms pack_y
#print axioms pack_z

end
end MaisO51
