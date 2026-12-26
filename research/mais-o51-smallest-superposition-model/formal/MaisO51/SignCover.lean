import MaisO51.Targets

/-! Rational enclosures and closed subdivisions for the ordered-ring tests of 9.2. -/
namespace MaisO51

abbrev Bounds := ℚ × ℚ
abbrev RationalBox (n : ℕ) := Fin n → Bounds
abbrev RealPoint (n : ℕ) := Fin n → ℝ

def Encloses (b : Bounds) (x : ℝ) : Prop := (b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ)

def InBox {n : ℕ} (b : RationalBox n) (x : RealPoint n) : Prop := ∀ i, Encloses (b i) (x i)

def orderedBox {n : ℕ} (b : RationalBox n) : Bool := decide (∀ i, (b i).1 ≤ (b i).2)

def addBounds (b c : Bounds) : Bounds := (b.1+c.1,b.2+c.2)

def mulBounds (b c : Bounds) : Bounds :=
  (min (min (b.1*c.1) (b.1*c.2)) (min (b.2*c.1) (b.2*c.2)),
   max (max (b.1*c.1) (b.1*c.2)) (max (b.2*c.1) (b.2*c.2)))

variable {n m : ℕ} {b : RationalBox n} {x : RealPoint n}

theorem ordered_nonempty (h : orderedBox b = true) : ∃ x, InBox b x := by
  have hb : ∀ i, (b i).1 ≤ (b i).2 := of_decide_eq_true h
  exact ⟨fun i => (b i).1,fun i => ⟨le_rfl,Rat.cast_le.mpr (hb i)⟩⟩

theorem enclose_add {a d : Bounds} {r s : ℝ} (hr : Encloses a r) (hs : Encloses d s) :
    Encloses (addBounds a d) (r+s) := by
  simp only [Encloses,addBounds,Rat.cast_add]
  exact ⟨add_le_add hr.1 hs.1,add_le_add hr.2 hs.2⟩

theorem interval_factor {l h r u v s : ℝ} (hr : l ≤ r ∧ r ≤ h)
    (hl : u ≤ l*s ∧ l*s ≤ v) (hh : u ≤ h*s ∧ h*s ≤ v) : u ≤ r*s ∧ r*s ≤ v := by
  rcases le_total 0 s with hs | hs
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hr.1 hs),
      (mul_le_mul_of_nonneg_right hr.2 hs).trans hh.2⟩
  · exact ⟨hh.1.trans (mul_le_mul_of_nonpos_right hr.2 hs),
      (mul_le_mul_of_nonpos_right hr.1 hs).trans hl.2⟩

theorem enclose_mul {a d : Bounds} {r s : ℝ} (hr : Encloses a r) (hs : Encloses d s) :
    Encloses (mulBounds a d) (r*s) := by
  unfold Encloses mulBounds
  simp only [Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  apply interval_factor hr
  · rw [mul_comm (a.1 : ℝ) s]
    apply interval_factor hs
    · rw [mul_comm (d.1 : ℝ) (a.1 : ℝ)]
      exact ⟨(min_le_left _ _).trans (min_le_left _ _),(le_max_left _ _).trans (le_max_left _ _)⟩
    · rw [mul_comm (d.2 : ℝ) (a.1 : ℝ)]
      exact ⟨(min_le_left _ _).trans (min_le_right _ _),(le_max_right _ _).trans (le_max_left _ _)⟩
  · rw [mul_comm (a.2 : ℝ) s]
    apply interval_factor hs
    · rw [mul_comm (d.1 : ℝ) (a.2 : ℝ)]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),(le_max_left _ _).trans (le_max_right _ _)⟩
    · rw [mul_comm (d.2 : ℝ) (a.2 : ℝ)]
      exact ⟨(min_le_right _ _).trans (min_le_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

def termBounds (b : RationalBox n) : Term n → Bounds
  | .var i => b i
  | .int z => ((z.1 : ℚ)-z.2,(z.1 : ℚ)-z.2)
  | .plus f g => addBounds (termBounds b f) (termBounds b g)
  | .times f g => mulBounds (termBounds b f) (termBounds b g)

theorem term_enclosure (hx : InBox b x) (f : Term n) :
    Encloses (termBounds b f) (evalTerm x f) := by
  induction f with
  | var i => exact hx i
  | int z => simp [Encloses,termBounds,evalTerm,intReal]
  | plus _ _ hf hg => exact enclose_add hf hg
  | times _ _ hf hg => exact enclose_mul hf hg

/-- Repeated affine interpolation, allowing several axes and repeated indices. -/
inductive ControlNet (n : ℕ)
  | coeff (q : ℚ)
  | mix (i : Fin n) (left right : ControlNet n)

def netFloor : ControlNet n → ℚ
  | .coeff q => q
  | .mix _ a d => min (netFloor a) (netFloor d)

noncomputable def blendParam (b : RationalBox n) (x : RealPoint n) (i : Fin n) : ℝ :=
  (x i - (b i).1) / ((b i).2 - ((b i).1 : ℝ))

noncomputable def evalNet (b : RationalBox n) (x : RealPoint n) : ControlNet n → ℝ
  | .coeff q => q
  | .mix i a d => (1-blendParam b x i)*evalNet b x a + blendParam b x i*evalNet b x d

theorem blend_unit (hx : InBox b x) (i : Fin n) :
    0 ≤ blendParam b x i ∧ blendParam b x i ≤ 1 := by
  obtain ⟨hl,hu⟩ := hx i
  unfold blendParam
  rcases (hl.trans hu).eq_or_lt with e | h
  · rw [e,sub_self,div_zero]
    exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub hu le_rfl)⟩

theorem net_lower (hx : InBox b x) (t : ControlNet n) :
    (netFloor t : ℝ) ≤ evalNet b x t := by
  induction t with
  | coeff q => exact le_rfl
  | mix i a d ha hd =>
    obtain ⟨hl,hu⟩ := blend_unit hx i
    simp only [netFloor,evalNet,Rat.cast_min]
    set r := min (netFloor a : ℝ) (netFloor d : ℝ)
    calc
      r = (1-blendParam b x i)*r + blendParam b x i*r := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ha)
        (sub_nonneg.mpr hu)) (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd) hl)

def lowerChild (b : RationalBox n) (i : Fin n) (q : ℚ) : RationalBox n :=
  fun j => if j = i then ((b j).1,q) else b j

def upperChild (b : RationalBox n) (i : Fin n) (q : ℚ) : RationalBox n :=
  fun j => if j = i then (q,(b j).2) else b j

theorem split_closed (hx : InBox b x) (i : Fin n) (q : ℚ) :
    InBox (lowerChild b i q) x ∨ InBox (upperChild b i q) x := by
  rcases le_total (x i) (q : ℝ) with h | h
  · left
    intro j
    unfold lowerChild
    split
    · subst j
      exact ⟨(hx i).1,h⟩
    · exact hx j
  · right
    intro j
    unfold upperChild
    split
    · subst j
      exact ⟨h,(hx i).2⟩
    · exact hx j

section
variable {f : Fin m → Term n}
inductive SignTree (n m : ℕ)
  | direct (test : Fin m)
  | bern (test : Fin m) (net : ControlNet n)
  | split (axis : Fin n) (cut : ℚ) (left right : SignTree n m)

def signPass (strict : Bool) (l : ℚ) : Bool := if strict then decide (0 < l) else decide (0 ≤ l)

def signGoal (strict : Bool) (v : ℝ) : Prop := if strict then 0 < v else 0 ≤ v

def treeCheck (strict : Bool) (f : Fin m → Term n) (b : RationalBox n) : SignTree n m → Bool
  | .direct j => signPass strict (termBounds b (f j)).1
  | .bern _ t => signPass strict (netFloor t)
  | .split i q a d => decide ((b i).1 ≤ q ∧ q ≤ (b i).2) &&
      treeCheck strict f (lowerChild b i q) a && treeCheck strict f (upperChild b i q) d

/-- Polynomial identities are Lean proof obligations, independent of the sign test. -/
def TreeIdentity (f : Fin m → Term n) (b : RationalBox n) : SignTree n m → Prop
  | .direct _ => True
  | .bern j t => ∀ x, InBox b x → evalTerm x (f j) = evalNet b x t
  | .split i q a d => TreeIdentity f (lowerChild b i q) a ∧ TreeIdentity f (upperChild b i q) d

def AcceptCover (strict : Bool) (f : Fin m → Term n) (b : RationalBox n) (t : SignTree n m) : Prop :=
  orderedBox b = true ∧ treeCheck strict f b t = true ∧ TreeIdentity f b t

theorem sign_pass_sound {strict : Bool} {l : ℚ} {v : ℝ} (h : signPass strict l = true)
    (hv : (l : ℝ) ≤ v) : signGoal strict v := by
  cases strict
  · exact (Rat.cast_nonneg.mpr (of_decide_eq_true h)).trans hv
  · exact (Rat.cast_pos.mpr (of_decide_eq_true h)).trans_le hv

theorem tree_sound {strict : Bool} {t : SignTree n m} (ok : treeCheck strict f b t = true)
    (he : TreeIdentity f b t) (hx : InBox b x) : ∃ j, signGoal strict (evalTerm x (f j)) := by
  induction t generalizing b with
  | direct j => exact ⟨j,sign_pass_sound ok (term_enclosure hx (f j)).1⟩
  | bern j t =>
    rw [TreeIdentity] at he
    exact ⟨j,by rw [he x hx]; exact sign_pass_sound ok (net_lower hx t)⟩
  | split i q a d ih ik =>
    simp only [treeCheck,Bool.and_eq_true] at ok
    rw [TreeIdentity] at he
    exact (split_closed hx i q).elim (ih ok.1.2 he.1) (ik ok.2 he.2)

theorem cover_sound {strict : Bool} {t : SignTree n m} (h : AcceptCover strict f b t) :
    (∃ y, InBox b y) ∧ ∀ y, InBox b y → ∃ j, signGoal strict (evalTerm y (f j)) :=
  ⟨ordered_nonempty h.1,fun _ hy => tree_sound h.2.1 h.2.2 hy⟩

theorem strict_exclusion {t : SignTree n m} (h : AcceptCover true f b t)
    (hx : InBox b x) (bad : ∀ j, evalTerm x (f j) ≤ 0) : False := by
  obtain ⟨j,hj⟩ := (cover_sound h).2 x hx
  exact (not_lt_of_ge (bad j)) hj

theorem positive_clearing {p q d : ℝ} (hd : 0 < d) (he : q = d*p) :
    (0 < q ↔ 0 < p) ∧ (0 ≤ q ↔ 0 ≤ p) ∧ (q = 0 ↔ p = 0) := by
  rw [he]
  exact ⟨mul_pos_iff_of_pos_left hd,mul_nonneg_iff_of_pos_left hd,
    by simp [hd.ne']⟩

/-- The upper sparsity corner charts in the residual comparison. -/
def OrderedDistances (r s t : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < u ∧ u ≤ 1 ∧ 0 < v ∧ v ≤ 1 ∧ s = r*u ∧ t = r*u*v

theorem distance_factors {r s t : ℝ} (hr : r ≤ 1) (hs : s ≤ r) (ht : t ≤ s) (hp : 0 < t) :
    OrderedDistances r s t := by
  have h := hp.trans_le ht
  have k := h.trans_le hs
  refine ⟨s/r,t/s,k,hr,div_pos h k,(div_le_one k).mpr hs,
    div_pos hp h,(div_le_one h).mpr ht,?_,?_⟩ <;> field_simp

theorem six_orders {r s t : ℝ} (hr : 0 < r ∧ r ≤ 1) (hs : 0 < s ∧ s ≤ 1)
    (ht : 0 < t ∧ t ≤ 1) :
    OrderedDistances r s t ∨ OrderedDistances r t s ∨ OrderedDistances s r t ∨
    OrderedDistances s t r ∨ OrderedDistances t r s ∨ OrderedDistances t s r := by
  rcases le_total r s with a | a
  · rcases le_total s t with k | k
    · exact Or.inr (.inr (.inr (.inr (.inr (distance_factors ht.2 k a hr.1)))))
    rcases le_total r t with l | l
    · exact Or.inr (.inr (.inr (.inl (distance_factors hs.2 k l hr.1))))
    · exact Or.inr (.inr (.inl (distance_factors hs.2 a l ht.1)))
  · rcases le_total r t with k | k
    · exact Or.inr (.inr (.inr (.inr (.inl (distance_factors ht.2 k a hs.1)))))
    rcases le_total s t with l | l
    · exact Or.inr (.inl (distance_factors hr.2 k l hs.1))
    · exact Or.inl (distance_factors hr.2 a l ht.1)

theorem residual_strip {x y q : ℝ} (hp : 0 < x*y) (hl : x*y ≤ q) (hu : q < 2*x*y) :
    ∃ u : ℝ, 0 ≤ u ∧ u < 1 ∧ q = x*y*(1+u) := by
  refine ⟨q/(x*y)-1, sub_nonneg.mpr ((one_le_div hp).mpr hl),?_,?_⟩
  · have h : q/(x*y) < 2 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith
  · rw [add_sub_cancel, mul_div_cancel₀ _ hp.ne']

/-- A two-test cover where neither test works on the entire interval. -/
def samplePair (j : Fin 2) : Term 1 :=
  .plus (.int (1,0)) (.times (.int (if j = 0 then (0,2) else (2,0))) (.var 0))

theorem split_example :
    AcceptCover true samplePair (fun _ => (-1,1)) (.split 0 0 (.direct 0) (.direct 1)) := by
  exact ⟨by decide,by norm_num [treeCheck,signPass,termBounds,addBounds,mulBounds,lowerChild,upperChild,samplePair],True.intro,True.intro⟩

theorem reject_gap :
    ¬ AcceptCover true samplePair (fun _ => (-1,1)) (.split 0 0 (.direct 0) (.direct 0)) := by
  intro h
  have bad := h.2.1
  norm_num [treeCheck,signPass,termBounds,addBounds,mulBounds,lowerChild,upperChild,samplePair] at bad

def sampleSquare (_ : Fin 1) : Term 1 := .plus (.times (.var 0) (.var 0)) (.int (2,0))

theorem bern_example :
    AcceptCover true sampleSquare (fun _ => (-1,1))
      (.bern 0 (.mix 0 (.mix 0 (.coeff 3) (.coeff 1)) (.mix 0 (.coeff 1) (.coeff 3)))) := by
  refine ⟨by decide,by decide,?_⟩
  rw [TreeIdentity]
  intro y _
  norm_num [sampleSquare,evalTerm,intReal,evalNet,blendParam]
  ring

theorem reject_forged_net :
    ¬ AcceptCover true sampleSquare (fun _ => (-1,1)) (.bern 0 (.coeff 9)) := by
  intro h
  have e := h.2.2
  rw [TreeIdentity] at e
  have bad := e (fun _ => 0) (by intro i; norm_num [Encloses])
  norm_num [sampleSquare,evalTerm,intReal,evalNet] at bad

theorem reject_zero_strict :
    signPass true 0 = false ∧ signPass false 0 = true := by decide

theorem interval_order (hx : InBox b x) (p q : Term n)
    (h : (termBounds b p).2 ≤ (termBounds b q).1) : Holds x (.le p q) :=
  (term_enclosure hx p).2.trans ((Rat.cast_le.mpr h).trans (term_enclosure hx q).1)

theorem interval_strict (hx : InBox b x) (p q : Term n)
    (h : (termBounds b p).2 < (termBounds b q).1) : Holds x (.neg (.le q p)) :=
  not_le.mpr ((term_enclosure hx p).2.trans_lt
    ((Rat.cast_lt.mpr h).trans_le (term_enclosure hx q).1))

theorem reject_reversed_box : orderedBox (n := 1) (fun _ => (1,0)) = false := by decide

#print axioms Bounds
#print axioms RationalBox
#print axioms RealPoint
#print axioms Encloses
#print axioms InBox
#print axioms orderedBox
#print axioms addBounds
#print axioms mulBounds
#print axioms ordered_nonempty
#print axioms enclose_add
#print axioms interval_factor
#print axioms enclose_mul
#print axioms termBounds
#print axioms term_enclosure
#print axioms ControlNet
#print axioms netFloor
#print axioms blendParam
#print axioms evalNet
#print axioms blend_unit
#print axioms net_lower
#print axioms lowerChild
#print axioms upperChild
#print axioms split_closed
#print axioms SignTree
#print axioms signPass
#print axioms signGoal
#print axioms treeCheck
#print axioms TreeIdentity
#print axioms AcceptCover
#print axioms sign_pass_sound
#print axioms tree_sound
#print axioms cover_sound
#print axioms strict_exclusion
#print axioms positive_clearing
#print axioms OrderedDistances
#print axioms distance_factors
#print axioms six_orders
#print axioms residual_strip
#print axioms samplePair
#print axioms split_example
#print axioms reject_gap
#print axioms sampleSquare
#print axioms bern_example
#print axioms reject_forged_net
#print axioms reject_zero_strict
#print axioms interval_order
#print axioms interval_strict
#print axioms reject_reversed_box

end
end MaisO51
