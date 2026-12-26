import MaisO51.PackBase

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def packCmp (b : ℕ) : ℕ → ℕ → Bool :=
  packTest ((b^9)^9) (packTest (b^9) (packTest b (fun x y => decide (x < y)) 9) 9) 9

def packedBox (b : ℕ) (p : List BoxTerm) (x y z : Fin 9 → BoxVector ℤ) : Bool :=
  rowsOK x && rowsOK y && rowsOK z &&
  decide (natEval p (rowBound x) (rowBound y) (rowBound z) false < b) &&
  decide (natEval p (rowBound x) (rowBound y) (rowBound z) true < b) &&
  packCmp b (natEval p (packRows ((b^9)^9) x) (packRows (b^9) y) (packRows b z) false)
    (natEval p (packRows ((b^9)^9) x) (packRows (b^9) y) (packRows b z) true)

theorem packed_valid {b : ℕ} {p : List BoxTerm} {x y z : Fin 9 → BoxVector ℤ}
    (h : packedBox b p x y z = true) : boxCheck p x y z = true := by
  simp only [packedBox,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hf⟩,hg⟩,ht⟩ := h
  have hh (s : Bool) (i j k : Fin 9) :
      natEval p (natRow (x i)) (natRow (y j)) (natRow (z k)) s < b := by
    apply lt_of_le_of_lt (natEval_mono p s (rowBound_ge x i) (rowBound_ge y j) (rowBound_ge z k))
    cases s
    · exact hf
    · exact hg
  have hk (s : Bool) (i j : Fin 9) :
      natEval p (natRow (x i)) (natRow (y j)) (packRows b z) s < b^9 := by
    rw [pack_z]
    exact pack9_lt (hh s i j)
  have hj (s : Bool) (i : Fin 9) :
      natEval p (natRow (x i)) (packRows (b^9) y) (packRows b z) s < (b^9)^9 := by
    rw [pack_y]
    exact pack9_lt (hk s i)
  apply natBox_valid
  simp only [natBoxCheck,hx,hy,hz,Bool.true_and,List.all_eq_true]
  intro i _ j _ k _
  unfold packCmp at ht
  rw [pack_x,pack_x] at ht
  have hi := pack9_sound (hj false) (hj true) ht i
  rw [pack_y,pack_y] at hi
  have hu := pack9_sound (hk false i) (hk true i) hi j
  rw [pack_z,pack_z] at hu
  exact pack9_sound (hh false i j) (hh true i j) hu k

theorem packed_reject : packedBox (2^128) [(1,1,0,0)] (boxMatrix 0 1 1)
    (boxMatrix 0 1 1) (boxMatrix 0 1 1) = false := by decide +kernel

theorem packed_sample : packedBox (2^384) thirdTensor (boxMatrix 126 127 128)
    (boxMatrix 122 123 256) (boxMatrix 122 123 256) = true := by decide +kernel

#print axioms packCmp
#print axioms packedBox
#print axioms packed_valid
#print axioms packed_reject
#print axioms packed_sample

end
end MaisO51
