import MaisO51.Targets
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace MaisO51
noncomputable section
open Set Metric NNReal

abbrev CubeSpace (n : ℕ) := Fin n → ℝ

abbrev CubePoly (n : ℕ) := List (ℤ × List (Fin n))

variable {n : ℕ}

def cubeMono (x : CubeSpace n) (l : List (Fin n)) := l.foldr (fun i v => x i*v) 1

def cubeEval (p : CubePoly n) (x : CubeSpace n) :=
  p.foldr (fun a v => (a.1:ℝ) * cubeMono x a.2 + v) 0

def cubeCost (p : CubePoly n) : ℕ :=
  p.foldr (fun a v => a.1.natAbs*(a.2.length+1) + v) 0

def inCube (x : CubeSpace n) := ∀ i, |x i| ≤ 1

theorem cube_mono_abs {x : CubeSpace n} (hx : inCube x) (l : List (Fin n)) :
    |cubeMono x l| ≤ 1 := by
  induction l with
  | nil => simp [cubeMono]
  | cons i l ih =>
    change |x i*cubeMono x l| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (hx i) ih (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem cube_mono_lip {x y : CubeSpace n} (hx : inCube x) (hy : inCube y) (l : List (Fin n)) :
    |cubeMono x l - cubeMono y l| ≤ l.length*‖x-y‖ := by
  induction l with
  | nil => simp [cubeMono]
  | cons i l ih =>
    change |x i*cubeMono x l-y i*cubeMono y l| ≤ ((l.length+1:ℕ):ℝ)*‖x-y‖
    have e : x i*cubeMono x l-y i*cubeMono y l =
        x i*(cubeMono x l-cubeMono y l)+(x i-y i)*cubeMono y l := by ring
    rw [e,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans ih
    · rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (cube_mono_abs hy l)).trans
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (x-y) i

theorem cube_bounds {x y : CubeSpace n} (hx : inCube x) (hy : inCube y) (p : CubePoly n) :
    |cubeEval p x| ≤ cubeCost p ∧ |cubeEval p x-cubeEval p y| ≤ cubeCost p*‖x-y‖ := by
  induction p with
  | nil => simp [cubeEval,cubeCost]
  | cons a p ih =>
    change |(a.1:ℝ)*cubeMono x a.2 + cubeEval p x| ≤
        ((a.1.natAbs*(a.2.length+1)+cubeCost p:ℕ):ℝ) ∧
      |(a.1:ℝ)*cubeMono x a.2 + cubeEval p x - ((a.1:ℝ)*cubeMono y a.2 + cubeEval p y)| ≤
        ((a.1.natAbs*(a.2.length+1)+cubeCost p:ℕ):ℝ)*‖x-y‖
    have he : (a.1.natAbs:ℝ) = |(a.1:ℝ)| := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,he]
    constructor
    · apply (abs_add_le _ _).trans
      apply add_le_add _ ih.1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((cube_mono_abs hx _).trans (by simp)) (abs_nonneg _)
    · rw [add_sub_add_comm,← mul_sub,add_mul]
      apply (abs_add_le _ _).trans
      apply add_le_add _ ih.2
      rw [abs_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (cube_mono_lip hx hy _).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

#print axioms CubeSpace
#print axioms CubePoly
#print axioms cubeMono
#print axioms cubeEval
#print axioms cubeCost
#print axioms inCube
#print axioms cube_mono_abs
#print axioms cube_mono_lip
#print axioms cube_bounds

end
end MaisO51
