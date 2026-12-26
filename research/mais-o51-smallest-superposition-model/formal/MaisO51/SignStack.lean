import MaisO51.FiniteProjection
import MaisO51.ThomSection

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {R B : Type} [CommRing R] [TopologicalSpace B]
variable {F : Set R[X]} {x y : R →+* ℝ}

def WallRoots (F : Set R[X]) (x : R →+* ℝ) : Set BoxPoint :=
  {t | ∃ p ∈ F, specRow p x ≠ 0 ∧ (specRow p x).eval t.val = 0}

theorem finite_walls (hf : F.Finite) (x : R →+* ℝ) : (WallRoots F x).Finite := by
  have h := hf.biUnion (fun p _ => (specRow p x).roots.toFinset.finite_toSet)
  apply (h.preimage (Subtype.val_injective.injOn)).subset
  rintro t ⟨p,hp,hn,he⟩
  exact mem_iUnion₂.mpr ⟨p,hp,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)⟩

theorem stack_tests (F : Set R[X]) (hf : F.Finite) :
    ∃ G : Set R[X], ∃ E : Set R, F ⊆ G ∧ G.Finite ∧ E.Finite ∧
      (∀ q ∈ G, derivative q ∈ G) ∧
      ∀ x y, Agree E x y → SignCovered (specRow '' G) x y ∧
        ∀ q ∈ G, specRow q x = 0 ↔ specRow q y = 0 := by
  obtain ⟨d,hd⟩ := (hf.image natDegree).bddAbove
  obtain ⟨D,hD,_,h⟩ := derivative_rows (d:=d) hf
    (fun q hq => Nat.le_succ_of_le (hd ⟨q,hq,rfl⟩))
  obtain ⟨A,hA,ha⟩ := finite_projection _ (hf.union hD)
  obtain ⟨C,hC,hc⟩ := coefficient_tests (hf.union hD)
  refine ⟨F ∪ D,A ∪ C,subset_union_left,hf.union hD,hA.union hC,
    fun q hq => Or.inr (h q hq),fun x y a => ?_⟩
  exact ⟨ha x y (fun c he => a c (Or.inl he)),
    fun q hq => same_zero (hc x y (fun c he => a c (Or.inr he)) q hq)⟩

theorem match_jets (hd : ∀ q ∈ F, derivative q ∈ F) {t u : ℝ}
    (h : MatchAt (specRow '' F) x y t u) {p : R[X]} (hp : p ∈ F) (i : ℕ) :
    SignMatch ((derivative^[i] (specRow p x)).eval t)
      ((derivative^[i] (specRow p y)).eval u) := by
  have hi : derivative^[i] p ∈ F := by
    induction i with
    | zero => exact hp
    | succ i ih => rw [Function.iterate_succ_apply']; exact hd _ ih
  rw [specRow,specRow,iterate_derivative_map,iterate_derivative_map]
  exact h.2.2 _ ⟨_,hi,rfl⟩

theorem sign_nonnegative {a b : ℝ} (h : SignMatch a b) : 0 ≤ a*b :=
  sign_weak (sign_same a) h (mul_self_nonneg a)

theorem match_unique (hd : ∀ q ∈ F, derivative q ∈ F) {t u v : BoxPoint}
    (h : MatchAt (specRow '' F) x y t u) (k : MatchAt (specRow '' F) x y t v)
    (hw : u ∈ WallRoots F y) : u = v := by
  obtain ⟨p,hp,hn,he⟩ := hw
  have hm (i : ℕ) := sign_trans (sign_symm (match_jets hd h hp i)) (match_jets hd k hp i)
  apply Subtype.ext
  exact thom_unique hn he ((sign_zero (hm 0)).mp he)
    (fun i => mul_nonneg_iff.mp (sign_nonnegative (hm i)))

theorem section_eval (a : B → R →+* ℝ) (ha : ∀ c, Continuous fun b => a b c)
    (q : R[X]) (i : ℕ) : Continuous fun z : B × BoxPoint =>
      (derivative^[i] (specRow q (a z.1))).eval z.2.val := by
  let p := derivative^[i] q
  have eq (z : B × BoxPoint) : (derivative^[i] (specRow q (a z.1))).eval z.2.val =
      ∑ j ∈ Finset.range (p.natDegree+1), (a z.1) (p.coeff j) * z.2.val ^ j := by
    rw [specRow,iterate_derivative_map]
    rw [eval_eq_sum_range' (n:=p.natDegree+1) (Nat.lt_succ_of_le natDegree_map_le)]
    simp only [coeff_map,p]
  simp_rw [eq]
  exact continuous_finset_sum _ fun j _ => ((ha _).comp continuous_fst).mul
    ((continuous_subtype_val.comp continuous_snd).pow j)

theorem reverse_match {t u : ℝ} (h : MatchAt (specRow '' F) x y t u) :
    MatchAt (specRow '' F) y x u t :=
  ⟨sign_symm h.1,sign_symm h.2.1,fun p hp => sign_symm (h.2.2 p hp)⟩

theorem carry_wall {t u : BoxPoint} (h : MatchAt (specRow '' F) x y t u)
    (hn : ∀ q ∈ F, specRow q x = 0 ↔ specRow q y = 0)
    (ht : t ∈ WallRoots F x) : u ∈ WallRoots F y := by
  obtain ⟨p,hp,he,hz⟩ := ht
  exact ⟨p,hp,mt (hn p hp).mpr he,(sign_zero (h.2.2 _ ⟨p,hp,rfl⟩)).mp hz⟩

theorem no_crossing [PreconnectedSpace B] {f g : B → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hne : ∀ b, f b ≠ g b) {b : B} (h : f b < g b) (c : B) :
    f c < g c := by
  by_contra! hc
  obtain ⟨z,he⟩ := intermediate_value_univ₂ (a:=b) (b:=c) hf hg h.le hc
  exact hne z he

theorem ordered_sections [PreconnectedSpace B] (a : B → R →+* ℝ)
    (ha : ∀ c, Continuous fun b => a b c) (o : B)
    (hd : ∀ q ∈ F, derivative q ∈ F)
    (hc : ∀ b c, SignCovered (specRow '' F) (a b) (a c) ∧
      ∀ q ∈ F, specRow q (a b) = 0 ↔ specRow q (a c) = 0) :
    ∃ r : ↥(WallRoots F (a o)) → B → BoxPoint,
      (∀ i, Continuous (r i)) ∧ (∀ i, r i o = i.val) ∧
      (∀ i b, MatchAt (specRow '' F) (a o) (a b) i.val (r i b)) ∧
      (∀ b, StrictMono (fun i => r i b)) ∧
      ∀ b, Set.range (fun i => r i b) = WallRoots F (a b) := by
  have ex (i : ↥(WallRoots F (a o))) (b : B) :
      ∃ u : BoxPoint, MatchAt (specRow '' F) (a o) (a b) i.val u := by
    obtain ⟨u,hu,m⟩ := (hc o b).1 _ i.val.property
    exact ⟨⟨u,hu⟩,m⟩
  choose r hr using ex
  have start (i) : r i o = i.val :=
    (match_unique hd (t:=i.val) (u:=i.val) (v:=r i o)
      ⟨sign_same _,sign_same _,fun _ _ => sign_same _⟩ (hr i o) i.property).symm
  have wall (i b) := carry_wall (t:=i.val) (u:=r i b) (hr i b) (hc o b).2 i.property
  have cont (i) : Continuous (r i) := by
    obtain ⟨q,hq,hn,he⟩ := i.property
    refine section_continuous (fun b => specRow q (a b)) _ (section_eval a ha q)
      (fun b => mt ((hc o b).2 q hq).mpr hn) ?_ ?_
    · exact fun b => (sign_zero ((hr i b).2.2 _ ⟨q,hq,rfl⟩)).mp he
    · intro k b c
      exact sign_nonnegative (sign_trans (sign_symm (match_jets hd (hr i b) hq k))
        (match_jets hd (hr i c) hq k))
  refine ⟨r,cont,start,hr,?_,?_⟩
  · intro b i j hij
    have ne (c) : (r i c).val ≠ (r j c).val := by
      intro e
      have eq : r i c = r j c := Subtype.ext e
      have m := reverse_match (hr i c)
      rw [eq] at m
      exact hij.ne (Subtype.ext (match_unique hd (t:=r j c) (u:=i.val) (v:=j.val)
        m (reverse_match (hr j c)) i.property))
    exact no_crossing (continuous_subtype_val.comp (cont i)) (continuous_subtype_val.comp (cont j))
      ne (b:=o) (by change (r i o).val < (r j o).val; rw [start,start]; exact hij) b
  · intro b
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      exact wall i b
    intro ht
    obtain ⟨u,hu,m⟩ := (hc b o).1 _ t.property
    let i : ↥(WallRoots F (a o)) := ⟨⟨u,hu⟩,carry_wall (t:=t) (u:=⟨u,hu⟩) m (hc b o).2 ht⟩
    exact ⟨i,match_unique hd (t:=i.val) (u:=r i b) (v:=t) (hr i b) (reverse_match m) (wall i b)⟩

theorem nonzero_sign [PreconnectedSpace B] (f : B → ℝ) (hf : Continuous f)
    (h : ∀ b, f b ≠ 0) (b c : B) : SignMatch (f b) (f c) := by
  have hn : ∀ b, (0 : ℝ) ≠ f b := fun d => (h d).symm
  exact ⟨⟨fun h' => no_crossing hf continuous_const h h' c,
           fun h' => no_crossing hf continuous_const h h' b⟩,
         ⟨fun h' => no_crossing continuous_const hf hn h' c,
           fun h' => no_crossing continuous_const hf hn h' b⟩⟩

theorem sector_sign [PreconnectedSpace B] (a : B → R →+* ℝ)
    (ha : ∀ c, Continuous fun b => a b c) (p : R[X])
    (hn : ∀ b c, specRow p (a b) = 0 ↔ specRow p (a c) = 0)
    (l r : B → BoxPoint) (hl : Continuous l) (hr : Continuous r)
    (hlt : ∀ b, l b < r b)
    (gap : ∀ b (t : BoxPoint), l b < t → t < r b → specRow p (a b) ≠ 0 →
      (specRow p (a b)).eval t.val ≠ 0)
    (b c : B) (t u : BoxPoint) (ht : t ∈ Ioo (l b) (r b)) (hu : u ∈ Ioo (l c) (r c)) :
    SignMatch ((specRow p (a b)).eval t.val) ((specRow p (a c)).eval u.val) := by
  by_cases h : specRow p (a b) = 0
  · rw [h,(hn b c).mp h]
    simp [SignMatch]
  have nz (d) : specRow p (a d) ≠ 0 := mt (hn b d).mpr h
  let m (d : B) : BoxPoint :=
    ⟨((l d).val+(r d).val)/2,by
      constructor <;> linarith [(l d).property.1,(l d).property.2,
        (r d).property.1,(r d).property.2]⟩
  have mid (d) : m d ∈ Ioo (l d) (r d) := by
    have e : (l d).val < (r d).val := hlt d
    exact ⟨show (l d).val < ((l d).val+(r d).val)/2 by linarith,
      show ((l d).val+(r d).val)/2 < (r d).val by linarith⟩
  have cm : Continuous m := (((continuous_subtype_val.comp hl).add
    (continuous_subtype_val.comp hr)).div_const 2).subtype_mk _
  have hm := nonzero_sign (fun d => (specRow p (a d)).eval (m d).val)
    ((section_eval a ha p 0).comp (continuous_id.prodMk cm))
    (fun d => gap d _ (mid d).1 (mid d).2 (nz d)) b c
  have aux (d : B) (v : BoxPoint) (hv : v ∈ Ioo (l d) (r d)) :
      SignMatch ((specRow p (a d)).eval v.val) ((specRow p (a d)).eval (m d).val) := by
    let U := Ioo (l d).val (r d).val
    haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have nn (w : U) : (specRow p (a d)).eval w.val ≠ 0 := by
      have hw : w.val ∈ Icc (-1 : ℝ) 1 :=
        ⟨(l d).property.1.trans w.property.1.le,w.property.2.le.trans (r d).property.2⟩
      exact gap d ⟨w.val,hw⟩ w.property.1 w.property.2 (nz d)
    exact nonzero_sign (fun w : U => (specRow p (a d)).eval w.val)
      ((specRow p (a d)).continuous.comp continuous_subtype_val) nn
      ⟨v.val,hv.1,hv.2⟩ ⟨(m d).val,(mid d).1,(mid d).2⟩
  exact sign_trans (aux b t ht) (sign_trans hm (sign_symm (aux c u hu)))

#print axioms WallRoots
#print axioms finite_walls
#print axioms stack_tests
#print axioms match_jets
#print axioms sign_nonnegative
#print axioms match_unique
#print axioms section_eval
#print axioms reverse_match
#print axioms carry_wall
#print axioms no_crossing
#print axioms ordered_sections
#print axioms nonzero_sign
#print axioms sector_sign

end
end MaisO51
