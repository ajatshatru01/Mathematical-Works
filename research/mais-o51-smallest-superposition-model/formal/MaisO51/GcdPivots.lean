import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination

namespace MaisO51
noncomputable section
open Polynomial

variable {K : Type} [Field K] {f g : K[X]}

def Short (f : K[X]) (n : ℕ) : Prop := f.degree < n

theorem short_of_ne {n : ℕ} (hf : f ≠ 0) :
    Short f n ↔ f.natDegree < n := (natDegree_lt_iff_degree_lt hf).symm

theorem short_dvd {n : ℕ} (h : Short f n) (hd : g ∣ f) (hn : n ≤ g.natDegree) :
    f = 0 := by
  by_contra hf
  exact (not_lt.mpr (hn.trans (natDegree_le_of_dvd hd hf))) ((short_of_ne hf).mp h)

def PivotRegular (f g : K[X]) (j : ℕ) : Prop :=
  ∀ u v : K[X], Short u (g.natDegree-j) → Short v (f.natDegree-j) →
    Short (u*f+v*g) j → u = 0 ∧ v = 0

variable [GCDMonoid K[X]]

theorem gcd_parts (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ a b : K[X], a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧
      GCDMonoid.gcd f g * a = f ∧ GCDMonoid.gcd f g * b = g := by
  exact ⟨_,_,left_div_gcd_ne_zero hf,right_div_gcd_ne_zero hg,
    isCoprime_div_gcd_div_gcd hg,
    EuclideanDomain.mul_div_cancel' (show GCDMonoid.gcd f g ≠ 0 from fun h => hf (zero_dvd_iff.mp (h ▸ gcd_dvd_left f g))) (gcd_dvd_left f g),
    EuclideanDomain.mul_div_cancel' (show GCDMonoid.gcd f g ≠ 0 from fun h => hf (zero_dvd_iff.mp (h ▸ gcd_dvd_left f g))) (gcd_dvd_right f g)⟩

theorem pivot_before (hf : f ≠ 0) (hg : g ≠ 0) {j : ℕ}
    (hj : j < (GCDMonoid.gcd f g).natDegree) : ¬ PivotRegular f g j := by
  obtain ⟨a,b,ha,hb,_,hu,hv⟩ := gcd_parts hf hg
  have hd : GCDMonoid.gcd f g ≠ 0 := left_ne_zero_of_mul (show GCDMonoid.gcd f g * a ≠ 0 by rw [hu]; exact hf)
  have eq : b*f+(-a)*g = 0 := by
    calc
      _ = b*(GCDMonoid.gcd f g*a)+(-a)*(GCDMonoid.gcd f g*b) := by rw [hu,hv]
      _ = 0 := by ring
  intro h
  apply hb
  refine (h b (-a) ?_ ?_ ?_).1
  · rw [short_of_ne hb,← hv,natDegree_mul hd hb]
    omega
  · rw [short_of_ne (neg_ne_zero.mpr ha),natDegree_neg,← hu,natDegree_mul hd ha]
    omega
  · rw [eq]; exact (degree_lt_iff_coeff_zero _ _).mpr (by simp)

theorem pivot_at (hf : f ≠ 0) (hg : g ≠ 0) :
    PivotRegular f g (GCDMonoid.gcd f g).natDegree := by
  obtain ⟨a,b,ha,hb,hab,hu,hv⟩ := gcd_parts hf hg
  let d := GCDMonoid.gcd f g
  have hd : d ≠ 0 := by intro he; exact hf (hu.symm.trans (by change d * a = 0; rw [he,zero_mul]))
  have da : f.natDegree = d.natDegree+a.natDegree := by
    exact (congrArg natDegree hu.symm).trans (natDegree_mul hd ha)
  have db : g.natDegree = d.natDegree+b.natDegree := by
    exact (congrArg natDegree hv.symm).trans (natDegree_mul hd hb)
  intro u v h₁ h₂ h
  have hh : d ∣ u*f+v*g := dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left f g) u)
    (dvd_mul_of_dvd_right (gcd_dvd_right f g) v)
  have e := short_dvd h hh le_rfl
  have e' : a*u+b*v = 0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero,← e]
    change d*a = f at hu
    change d*b = g at hv
    rw [← hu,← hv]
    ring
  have bu : b ∣ u := hab.symm.dvd_of_dvd_mul_left
    ⟨-v,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e'⟩
  have av : a ∣ v := hab.dvd_of_dvd_mul_left
    ⟨-u,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right e'⟩
  exact ⟨short_dvd h₁ bu (by change g.natDegree-d.natDegree ≤ _; omega),
    short_dvd h₂ av (by change f.natDegree-d.natDegree ≤ _; omega)⟩


theorem pivot_first (hf : f ≠ 0) (hg : g ≠ 0) :
    IsLeast {j : ℕ | j ≤ min f.natDegree g.natDegree ∧ PivotRegular f g j}
      (GCDMonoid.gcd f g).natDegree :=
  ⟨⟨le_min (natDegree_le_of_dvd (gcd_dvd_left f g) hf)
    (natDegree_le_of_dvd (gcd_dvd_right f g) hg), pivot_at hf hg⟩,
    fun _ h => le_of_not_gt fun hlt => pivot_before hf hg hlt h.2⟩

theorem pivot_invariance {a b : K[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (h₁ : f.natDegree = a.natDegree)
    (h₂ : g.natDegree = b.natDegree)
    (h : ∀ j < min f.natDegree g.natDegree, PivotRegular f g j ↔ PivotRegular a b j) :
    (GCDMonoid.gcd f g).natDegree = (GCDMonoid.gcd a b).natDegree := by
  have hu := (pivot_first ha hb).1.1
  rw [← h₁,← h₂] at hu
  rcases lt_trichotomy (GCDMonoid.gcd f g).natDegree (GCDMonoid.gcd a b).natDegree with h'|h'|h'
  · exact (pivot_before ha hb h' ((h _ (h'.trans_le hu)).mp (pivot_at hf hg))).elim
  · exact h'
  · exact (pivot_before hf hg h' ((h _ (h'.trans_le (pivot_first hf hg).1.1)).mpr
      (pivot_at ha hb))).elim

omit [GCDMonoid K[X]] in
theorem degree_survival (h : ∀ i, f.coeff i = 0 ↔ g.coeff i = 0) :
    (f = 0 ↔ g = 0) ∧ f.degree = g.degree := by
  have hs : f.support = g.support := by
    ext i
    simp only [mem_support_iff, ne_eq, h]
  exact ⟨by simp only [← support_eq_empty, hs], by unfold degree; rw [hs]⟩

#print axioms Short
#print axioms short_of_ne
#print axioms short_dvd
#print axioms PivotRegular
#print axioms gcd_parts
#print axioms pivot_before
#print axioms pivot_at
#print axioms pivot_first
#print axioms pivot_invariance
#print axioms degree_survival

end
end MaisO51
