import MaisO51.SignLift

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


abbrev PolyRow (B : Type) := B → ℝ[X]

variable {B : Type} {F : Set (PolyRow B)} {x y : B} {t u : ℝ}

def fibreRows (F : Set (PolyRow B)) (x : B) : Set ℝ[X] := (fun f => f x) '' F

def MatchAt (F : Set (PolyRow B)) (x y : B) (t u : ℝ) : Prop :=
  SignMatch (t+1) (u+1) ∧ SignMatch (t-1) (u-1) ∧
    ∀ f ∈ F, SignMatch ((f x).eval t) ((f y).eval u)

def WallAt (F : Set (PolyRow B)) (x : B) (t : ℝ) : Prop :=
  t = -1 ∨ t = 1 ∨ ∃ f ∈ F, f x ≠ 0 ∧ (f x).eval t = 0

theorem off_wall (ht : t ∈ Icc (-1 : ℝ) 1) (h : ¬ WallAt F x t) :
    t ∈ OpenRow (fibreRows F x) t := by
  refine ⟨⟨lt_of_le_of_ne ht.1 (fun he => h (.inl he.symm)),
    lt_of_le_of_ne ht.2 (fun he => h (.inr (.inl he)))⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩ hn
  exact mul_self_pos.mpr fun he => h (.inr (.inr ⟨f,hf,hn,he⟩))

theorem match_open (h : MatchAt F x y t u) (hn : ∀ f ∈ F, f x = 0 ↔ f y = 0)
    (ht : t ∈ OpenRow (fibreRows F x) t) : u ∈ OpenRow (fibreRows F y) u := by
  have hl := h.1.2.mp (by linarith [ht.1.1])
  have hr := h.2.1.1.mp (by linarith [ht.1.2])
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩ he
  apply mul_self_pos.mpr
  apply mt (sign_zero (h.2.2 f hf)).mpr
  exact left_ne_zero_of_mul (ht.2 _ ⟨f,hf,rfl⟩ (mt (hn f hf).mp he)).ne'

theorem move_inside (h : MatchAt F x y t u) {v : ℝ}
    (hv : v ∈ OpenRow (fibreRows F y) u) (hu : u ∈ OpenRow (fibreRows F y) u) :
    MatchAt F x y t v := by
  refine ⟨sign_trans h.1 (sign_pos_mul (mul_pos (by linarith [hu.1.1]) (by linarith [hv.1.1]))),
    sign_trans h.2.1 (sign_pos_mul (mul_pos_of_neg_of_neg (by linarith [hu.1.2])
      (by linarith [hv.1.2]))), fun f hf => sign_trans (h.2.2 f hf) ?_⟩
  by_cases he : f y = 0
  · simp [he,SignMatch]
  exact sign_pos_mul (hv.2 _ ⟨f,hf,rfl⟩ he)

def SignCovered (F : Set (PolyRow B)) (x y : B) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, ∃ u ∈ Icc (-1 : ℝ) 1, MatchAt F x y t u

theorem extend_row {p : PolyRow B} (hf : F.Finite)
    (hd : DiffClosed (fibreRows F y))
    (hn : ∀ f ∈ F, f x = 0 ↔ f y = 0)
    (hp : (p x).natDegree ≠ 0) (hdp : derivative (p x) ∈ fibreRows F x)
    (hc : SignCovered F x y)
    (hw : ∀ a ∈ Icc (-1 : ℝ) 1, WallAt F x a →
      ∃ b ∈ Icc (-1 : ℝ) 1, MatchAt F x y a b ∧ SignMatch ((p x).eval a) ((p y).eval b)) :
    SignCovered (insert p F) x y := by
  intro t ht
  suffices ∃ u ∈ Icc (-1 : ℝ) 1, MatchAt F x y t u ∧ SignMatch ((p x).eval t) ((p y).eval u) by
    obtain ⟨u,hu,hm,he⟩ := this
    refine ⟨u,hu,hm.1,hm.2.1,?_⟩
    rintro f (rfl|h)
    · exact he
    · exact hm.2.2 f h
  by_cases h : WallAt F x t
  · exact hw t ht h
  obtain ⟨u,_,hm⟩ := hc t ht
  have hx := off_wall ht h
  have hy := match_open hm hn hx
  have hne : derivative (p x) ≠ 0 := fun e => hp (natDegree_eq_zero_of_derivative_eq_zero e)
  have he := left_ne_zero_of_mul (hx.2 _ hdp hne).ne'
  have aux (a : ℝ) (ha : a ∈ WeakRow (fibreRows F x) t) (ha' : a ∉ OpenRow (fibreRows F x) t) :
      ∃ b ∈ WeakRow (fibreRows F y) u, SignMatch ((p x).eval a) ((p y).eval b) := by
    have wa : WallAt F x a := by
      by_contra h'
      apply ha'
      refine ⟨(off_wall ha.1 h').1, fun q hq hne' => ?_⟩
      exact lt_of_le_of_ne (ha.2 q hq) (Ne.symm (mul_ne_zero
        (left_ne_zero_of_mul (hx.2 q hq hne').ne')
        (left_ne_zero_of_mul ((off_wall ha.1 h').2 q hq hne').ne')))
    obtain ⟨b,hb,m,e⟩ := hw a ha.1 wa
    refine ⟨b,⟨hb,?_⟩,e⟩
    rintro _ ⟨f,hf',rfl⟩
    exact sign_weak (hm.2.2 f hf') (m.2.2 f hf') (ha.2 _ ⟨f,hf',rfl⟩)
  obtain ⟨v,hv,e⟩ := boundary_lift (hf.image _) hx he hdp hd hy aux
  exact ⟨v,Ioo_subset_Icc_self hv.1,move_inside hm hv hy,e⟩

#print axioms PolyRow
#print axioms fibreRows
#print axioms MatchAt
#print axioms WallAt
#print axioms off_wall
#print axioms match_open
#print axioms move_inside
#print axioms SignCovered
#print axioms extend_row

end
end MaisO51
