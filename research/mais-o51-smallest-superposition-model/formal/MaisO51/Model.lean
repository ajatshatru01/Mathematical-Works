import MaisO51
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.Set.Card

/-! Physical model of MAIS-O51. The parameter restrictions are explicit predicates.
The original loss is a single joint expectation, with the penalty outside it. -/

namespace MaisO51
open MeasureTheory
noncomputable section

structure Parameters where
  S : ℝ
  I : ℝ
  lam : ℝ

structure Config where
  w₁ : ℝ
  w₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ

def RayDomain (S I : ℝ) : Prop := 0 < S ∧ S < 1 ∧ 0 < I

def Admissible (p : Parameters) : Prop := RayDomain p.S p.I ∧ 0 < p.lam

def coords (z : Config) : ℝ × ℝ × ℝ × ℝ := (z.w₁, z.w₂, z.b₁, z.b₂)

def relu (x : ℝ) : ℝ := max x 0

def inputLaw (S : ℝ) : Measure ℝ :=
  ENNReal.ofReal S • Measure.dirac (0 : ℝ) +
  ENNReal.ofReal (qVal S) • (volume.restrict (Set.Icc (0 : ℝ) 1))

def jointLaw (S : ℝ) : Measure (ℝ × ℝ) := (inputLaw S).prod (inputLaw S)

def firstError (z : Config) (xy : ℝ × ℝ) : ℝ :=
  (xy.1 - relu (z.w₁ ^ 2 * xy.1 + z.w₁ * z.w₂ * xy.2 + z.b₁)) ^ 2

def secondError (z : Config) (xy : ℝ × ℝ) : ℝ :=
  (xy.2 - relu (z.w₁ * z.w₂ * xy.1 + z.w₂ ^ 2 * xy.2 + z.b₂)) ^ 2

def reconstruction (I : ℝ) (z : Config) (xy : ℝ × ℝ) : ℝ :=
  firstError z xy + I * secondError z xy

def penalty (lam : ℝ) (z : Config) : ℝ := 2 * lam * z.w₁ ^ 2 * z.w₂ ^ 2

def loss (p : Parameters) (z : Config) : ℝ :=
  (∫ xy, reconstruction p.I z xy ∂jointLaw p.S) + penalty p.lam z

def Axis (z : Config) : Prop := z.w₁ * z.w₂ = 0

def axisValue (S I : ℝ) : ℝ := min 1 I * vVal S

def flipWeights (z : Config) : Config := ⟨-z.w₁, -z.w₂, z.b₁, z.b₂⟩

def SameOrbit (x y : Config) : Prop := y = x ∨ y = flipWeights x

def exchangeFeatures (z : Config) : Config := ⟨z.w₂, z.w₁, z.b₂, z.b₁⟩

def dual (p : Parameters) : Parameters := ⟨p.S, 1 / p.I, p.lam / p.I⟩

def axisFamily (S I : ℝ) (z : Config) : Prop :=
  (I ≤ 1 ∧ SameOrbit ⟨1, 0, 0, muVal S⟩ z) ∨
  (1 ≤ I ∧ SameOrbit ⟨0, 1, muVal S, 0⟩ z)

def Winner (p : Parameters) (z : Config) : Prop := ∀ y : Config, loss p z ≤ loss p y

def winners (p : Parameters) : Set Config := {z | Winner p z}

def MinimumAt (p : Parameters) (m : ℝ) : Prop := ∃ z, Winner p z ∧ loss p z = m

def Superposition (p : Parameters) : Prop := ¬ ∃ z, Winner p z ∧ Axis z

def Coexistence (p : Parameters) : Prop :=
  (∃ x, Winner p x ∧ Axis x) ∧ ∃ y, Winner p y ∧ ¬ Axis y

def Improves (S I l : ℝ) : Prop :=
  0 < l ∧ ∃ z, loss ⟨S, I, l⟩ z < axisValue S I

def Cut (S I c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ l : ℝ, 0 < l → (Improves S I l ↔ l < c)

end
end MaisO51
