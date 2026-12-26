import MaisO51.ThomIntervals
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {a b t : ℝ} {p : ℝ[X]} {S : Set ℝ[X]}

def DiffClosed (S : Set ℝ[X]) : Prop :=
  ∀ p ∈ S, derivative p ∈ S

def OpenRow (S : Set ℝ[X]) (t : ℝ) : Set ℝ :=
  {u | u ∈ Ioo (-1 : ℝ) 1 ∧ ∀ p ∈ S, p ≠ 0 → 0 < p.eval t * p.eval u}

def WeakRow (S : Set ℝ[X]) (t : ℝ) : Set ℝ :=
  {u | u ∈ Icc (-1 : ℝ) 1 ∧ ∀ p ∈ S, 0 ≤ p.eval t * p.eval u}

theorem openRow_open (hf : S.Finite) (t : ℝ) : IsOpen (OpenRow S t) := by
  have eq : OpenRow S t = Ioo (-1 : ℝ) 1 ∩
      ⋂ p ∈ S, ⋂ (_ : p ≠ 0), {u | 0 < p.eval t * p.eval u} := by
    ext u
    simp only [OpenRow,mem_inter_iff,mem_iInter,mem_setOf_eq]
  rw [eq]
  apply isOpen_Ioo.inter
  exact hf.isOpen_biInter fun p _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_const.mul p.continuous)

theorem weak_contains : closure (OpenRow S t) ⊆ WeakRow S t := by
  intro u hu
  refine ⟨closure_minimal (fun _ h => Ioo_subset_Icc_self h.1) isClosed_Icc hu, ?_⟩
  intro p hp
  by_cases h : p = 0
  · simp [h]
  exact closure_minimal (t := {v | 0 ≤ p.eval t * p.eval v})
    (fun _ hv => (hv.2 p hp h).le)
    (isClosed_le continuous_const (continuous_const.mul p.continuous)) hu

theorem jet_weak (hd : DiffClosed S) (hp : p ∈ S) (h : b ∈ WeakRow S a) :
    JetCompatible p a b := by
  intro i
  apply mul_nonneg_iff.mp
  apply h.2
  induction i with
  | zero => exact hp
  | succ i ih => rw [Function.iterate_succ_apply']; exact hd _ ih

theorem positive_between (hs : InteriorSign p a b) (hn : p.eval t ≠ 0)
    (he : t = a ∨ t = b) {u : ℝ} (hu : u ∈ Ioo a b) : 0 < p.eval t * p.eval u := by
  have ht : t ∈ closure (Ioo a b) := by
    have h := (hu.1.trans hu.2).le
    rw [closure_Ioo (hu.1.trans hu.2).ne]
    rcases he with rfl|rfl
    · exact left_mem_Icc.mpr h
    · exact right_mem_Icc.mpr h
  rcases hs with h|h
  · have hx : 0 ≤ p.eval t := closure_minimal (t := {x | 0 ≤ p.eval x})
      (fun _ hy => (h _ hy).le) (isClosed_le continuous_const p.continuous) ht
    exact mul_pos (lt_of_le_of_ne hx hn.symm) (h _ hu)
  · have hx : p.eval t ≤ 0 := closure_minimal (t := {x | p.eval x ≤ 0})
      (fun _ hy => (h _ hy).le) (isClosed_le p.continuous continuous_const) ht
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hx hn) (h _ hu)

theorem row_right (hd : DiffClosed S) (ht : t ∈ OpenRow S t)
    (hb : b ∈ WeakRow S t) : Ioo t b ⊆ OpenRow S t := by
  intro x hx
  refine ⟨⟨ht.1.1.trans hx.1,hx.2.trans_le hb.1.2⟩,fun p hp hn => ?_⟩
  exact positive_between (thom_inside hn (jet_weak hd hp hb))
    (left_ne_zero_of_mul (ht.2 p hp hn).ne') (Or.inl rfl) hx

theorem row_left (hd : DiffClosed S) (ht : t ∈ OpenRow S t)
    (ha : a ∈ WeakRow S t) : Ioo a t ⊆ OpenRow S t := by
  intro x hx
  refine ⟨⟨ha.1.1.trans_lt hx.1,hx.2.trans ht.1.2⟩,fun p hp hn => ?_⟩
  exact positive_between (thom_inside hn (jet_reverse (jet_weak hd hp ha)))
    (left_ne_zero_of_mul (ht.2 p hp hn).ne') (Or.inr rfl) hx

theorem weak_closure (hd : DiffClosed S) (ht : t ∈ OpenRow S t) :
    WeakRow S t = closure (OpenRow S t) := by
  refine Subset.antisymm ?_ weak_contains
  intro x hx
  rcases lt_trichotomy t x with h|rfl|h
  · apply closure_mono (row_right hd ht hx)
    rw [closure_Ioo h.ne]
    exact right_mem_Icc.mpr h.le
  · exact subset_closure ht
  · apply closure_mono (row_left hd ht hx)
    rw [closure_Ioo h.ne]
    exact left_mem_Icc.mpr h.le

theorem row_connected (hd : DiffClosed S) (ht : t ∈ OpenRow S t) :
    IsPreconnected (OpenRow S t) := by
  apply Set.OrdConnected.isPreconnected
  constructor
  intro x hx y hy z hz
  rcases hz.1.eq_or_lt with h|h
  · exact h ▸ hx
  rcases hz.2.eq_or_lt with e|k
  · exact e.symm ▸ hy
  rcases lt_trichotomy z t with l|rfl|l
  · exact row_left hd ht (weak_contains (subset_closure hx)) ⟨h,l⟩
  · exact ht
  · exact row_right hd ht (weak_contains (subset_closure hy)) ⟨l,k⟩

theorem row_extrema (hf : S.Finite) (ht : t ∈ OpenRow S t)
    (hp : (derivative p).eval t ≠ 0) (hd : derivative p ∈ S) :
    (∃ a ∈ closure (OpenRow S t), a ∉ OpenRow S t ∧ p.eval a < p.eval t) ∧
    (∃ b ∈ closure (OpenRow S t), b ∉ OpenRow S t ∧ p.eval t < p.eval b) := by
  have hc : IsCompact (closure (OpenRow S t)) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (fun _ hx => (weak_contains hx).1)
  have h' := subset_closure ht
  have hn : derivative p ≠ 0 := by intro h; simp [h] at hp
  have aux (x : ℝ) (hx : IsLocalExtr (fun u => p.eval u) x) : x ∉ OpenRow S t := by
    intro h
    have he := hx.deriv_eq_zero
    rw [p.deriv] at he
    exact (right_ne_zero_of_mul (h.2 _ hd hn).ne') he
  have nh {x : ℝ} (hx : x ∈ OpenRow S t) : closure (OpenRow S t) ∈ 𝓝 x :=
    mem_of_superset ((openRow_open hf t).mem_nhds hx) subset_closure
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn ⟨t,h'⟩ p.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn ⟨t,h'⟩ p.continuousOn
  refine ⟨⟨a,ha,fun h => aux a (Or.inl (hmin.isLocalMin (nh h))) h,?_⟩,
    ⟨b,hb,fun h => aux b (Or.inr (hmax.isLocalMax (nh h))) h,?_⟩⟩
  · refine lt_of_le_of_ne (hmin h') fun he => aux t (Or.inl ?_) ht
    exact Filter.eventually_of_mem (nh ht) fun _ hx => he.ge.trans (hmin hx)
  · refine lt_of_le_of_ne (hmax h') fun he => aux t (Or.inr ?_) ht
    exact Filter.eventually_of_mem (nh ht) fun _ hx => (hmax hx).trans he.ge

#print axioms DiffClosed
#print axioms OpenRow
#print axioms WeakRow
#print axioms openRow_open
#print axioms weak_contains
#print axioms jet_weak
#print axioms positive_between
#print axioms row_right
#print axioms row_left
#print axioms weak_closure
#print axioms row_connected
#print axioms row_extrema

end
end MaisO51
