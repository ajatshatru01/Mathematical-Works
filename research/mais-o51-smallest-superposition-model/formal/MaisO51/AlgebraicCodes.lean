import MaisO51.Exact
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Polynomial.Roots

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology

def signedInt (i : ZCode) : ℤ := i.1 - (i.2 : ℤ)

def putInt (a : ℤ) : ZCode := (a.toNat,(-a).toNat)

theorem signed_put (a : ℤ) : signedInt (putInt a) = a := by
  unfold signedInt putInt
  dsimp
  omega

theorem put_rat (q : ℚ) : ∃ c : QCode, ratReal c = (q : ℝ) := by
  refine ⟨(putInt q.num,q.den-1),?_⟩
  have e : ((q.den-1 : ℕ) : ℝ)+1 = q.den := by exact_mod_cast Nat.sub_add_cancel q.den_pos
  have h : intReal (putInt q.num) = (q.num : ℝ) := by
    have e' := congrArg (fun n : ℤ => (n : ℝ)) (signed_put q.num)
    simpa [signedInt,intReal] using e'
  simp only [ratReal,h,e,Rat.cast_def]

def codePoly (w : List ZCode) : ℤ[X] := w.foldr (fun i p => C (signedInt i)+X*p) 0

theorem code_eval (w : List ZCode) (x : ℝ) :
    aeval x (codePoly w) = w.foldr (fun i y => intReal i+x*y) (0 : ℝ) := by
  induction w with
  | nil => simp [codePoly]
  | cons a w ih =>
    change aeval x (C (signedInt a) + X * codePoly w) = _
    simp [ih,signedInt,intReal]

theorem code_exists (p : ℤ[X]) : ∃ w, codePoly w = p := by
  induction p using WellFounded.induction (measure (fun p : ℤ[X] => p.natDegree)).wf with
  | h p ih =>
    by_cases hp : p.natDegree = 0
    · refine ⟨[putInt (p.coeff 0)],?_⟩
      simpa [codePoly,signed_put] using (eq_C_of_natDegree_eq_zero hp).symm
    obtain ⟨w,hw⟩ := ih p.divX (by
      change p.divX.natDegree < p.natDegree
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega)
    refine ⟨putInt (p.coeff 0) :: w,?_⟩
    change C (signedInt (putInt (p.coeff 0))) + X * codePoly w = _
    rw [signed_put,hw,add_comm,mul_comm,divX_mul_X_add]

theorem code_root (c : AlgCode) (x : ℝ) :
    rootOf c x ↔ ratReal c.2.1 < x ∧ x < ratReal c.2.2 ∧ aeval x (codePoly c.1) = 0 := by
  rw [code_eval]
  rfl

theorem represented_nonzero {c : AlgCode} {x : ℝ} (h : Represents c x) :
    codePoly c.1 ≠ 0 := by
  intro e
  obtain ⟨y,hy,hy'⟩ := exists_between h.1.1
  exact hy'.ne (h.2 y ((code_root _ _).mpr ⟨hy,hy'.trans h.1.2.1,by rw [e,map_zero]⟩))

theorem representation_unique {c : AlgCode} {x y : ℝ} (h : Represents c x)
    (k : Represents c y) : x = y := k.2 x h.1

theorem represent_isolated (p : ℤ[X]) {x : ℝ} (hp : p ≠ 0) (hx : aeval x p = 0) :
    ∃ c : AlgCode, Represents c x := by
  classical
  have hf : (p.rootSet ℝ).Finite := by exact Set.toFinite _
  have ho := (hf.diff (t := {x})).isClosed.isOpen_compl
  obtain ⟨a,b,hab,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (show x ∈ (p.rootSet ℝ \ {x})ᶜ by simp))
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn hab.1
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hab.2
  obtain ⟨s,hs⟩ := put_rat l
  obtain ⟨t,ht⟩ := put_rat r
  obtain ⟨w,hw⟩ := code_exists p
  refine ⟨(w,s,t),?_,?_⟩
  · rw [code_root]
    exact ⟨hs.trans_lt hl',hr.trans_eq ht.symm,by simpa only [hw] using hx⟩
  · intro y hy
    rw [code_root] at hy
    simp only [hw,hs,ht] at hy
    by_contra hn
    exact hu (show y ∈ Ioo a b from ⟨hl.trans hy.1,hy.2.1.trans hr'⟩)
      ⟨(mem_rootSet_of_ne hp).mpr hy.2.2,hn⟩

theorem code_adequacy : CodeAdequacy := by
  intro x
  rw [← IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ]
  constructor
  · rintro ⟨p,hp,hx⟩
    exact represent_isolated p hp hx
  · rintro ⟨c,hc⟩
    exact ⟨codePoly c.1,represented_nonzero hc,((code_root _ _).mp hc.1).2.2⟩

#print axioms signedInt
#print axioms putInt
#print axioms signed_put
#print axioms put_rat
#print axioms codePoly
#print axioms code_eval
#print axioms code_exists
#print axioms code_root
#print axioms represented_nonzero
#print axioms representation_unique
#print axioms represent_isolated
#print axioms code_adequacy

end
end MaisO51
