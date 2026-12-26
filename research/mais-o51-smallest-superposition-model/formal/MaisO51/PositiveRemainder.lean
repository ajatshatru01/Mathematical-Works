import MaisO51.SignLift
import Mathlib.Algebra.Polynomial.EraseLead

namespace MaisO51
noncomputable section
open Polynomial Set Filter Topology


variable {R : Type} [CommRing R]

def specRow (p : R[X]) (x : R →+* ℝ) := p.map x

theorem erase_drop {p : R[X]} (h : 0 < p.natDegree) :
    p.eraseLead.natDegree < p.natDegree := by
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with he|he
  · exact he
  · rwa [he,natDegree_zero]

theorem erase_specialize {p : R[X]} {x : R →+* ℝ} (he : x p.leadingCoeff = 0) :
    specRow p.eraseLead x = specRow p x := by
  have h := congrArg (Polynomial.map x) (eraseLead_add_C_mul_X_pow p)
  simpa only [specRow,Polynomial.map_add,Polynomial.map_mul,map_C,he,map_zero,zero_mul,add_zero] using h

def reduceAt (p q : R[X]) :=
  C q.leadingCoeff * (C q.leadingCoeff * p.eraseLead -
    C p.leadingCoeff * (X^(p.natDegree-q.natDegree) * q.eraseLead))

theorem reduce_drop {p q : R[X]} (hq : 0 < q.natDegree) (h : q.natDegree ≤ p.natDegree) :
    (reduceAt p q).natDegree < p.natDegree := by
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (erase_drop (hq.trans_le h))
  · apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt natDegree_mul_le
    haveI : Nontrivial R := ⟨⟨q.leadingCoeff,0,leadingCoeff_ne_zero.mpr
      (fun he => by simp [he] at hq)⟩⟩
    rw [natDegree_X_pow]
    have := erase_drop hq
    omega

theorem reduce_value {p q : R[X]} (h : q.natDegree ≤ p.natDegree)
    (x : R →+* ℝ) (t : ℝ) (hz : (specRow q x).eval t = 0) :
    (specRow (reduceAt p q) x).eval t = (x q.leadingCoeff)^2 * (specRow p x).eval t := by
  have aux (f : R[X]) : (specRow f.eraseLead x).eval t =
      (specRow f x).eval t - x f.leadingCoeff*t^f.natDegree := by
    apply eq_sub_of_add_eq
    have he := congrArg (fun r => (specRow r x).eval t) (eraseLead_add_C_mul_X_pow f)
    simpa only [specRow,Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,eval_add,eval_mul,eval_C,eval_pow,eval_X] using he
  unfold specRow at *
  simp only [reduceAt,Polynomial.map_mul,Polynomial.map_sub,map_C,Polynomial.map_pow,
    map_X,eval_mul,eval_sub,eval_C,eval_pow,eval_X]
  rw [aux p,aux q,hz]
  have ht : t^p.natDegree = t^(p.natDegree-q.natDegree)*t^q.natDegree := by
    rw [← pow_add,Nat.sub_add_cancel h]
  rw [ht]
  ring

theorem positive_remainder (p q : R[X]) (hq : 0 < q.natDegree) :
    ∃ r : R[X], r.natDegree < q.natDegree ∧
      ∀ (x : R →+* ℝ) (t : ℝ), x q.leadingCoeff ≠ 0 → (specRow q x).eval t = 0 →
        SignMatch ((specRow p x).eval t) ((specRow r x).eval t) := by
  by_cases h : q.natDegree ≤ p.natDegree
  · obtain ⟨r,hr,he⟩ := positive_remainder (reduceAt p q) q hq
    refine ⟨r,hr,fun x t hn hz => sign_trans ?_ (he x t hn hz)⟩
    rw [reduce_value h x t hz]
    exact sign_match_scale (sq_pos_of_ne_zero hn)
  · exact ⟨p,lt_of_not_ge h,fun _ _ _ _ => sign_same _⟩
termination_by p.natDegree
decreasing_by exact reduce_drop hq h

#print axioms specRow
#print axioms erase_drop
#print axioms erase_specialize
#print axioms reduceAt
#print axioms reduce_drop
#print axioms reduce_value
#print axioms positive_remainder

end
end MaisO51
