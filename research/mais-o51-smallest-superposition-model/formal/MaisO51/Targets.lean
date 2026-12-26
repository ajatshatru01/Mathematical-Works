import MaisO51.Exact
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The intended end theorem is a proposition, with no inhabitant supplied here.
Its mathematical statements refer directly to the original joint integral. -/
namespace MaisO51
open MeasureTheory
noncomputable section

def ProbabilityTarget : Prop :=
  ∀ S : ℝ, 0 < S → S < 1 →
    IsProbabilityMeasure (inputLaw S) ∧ IsProbabilityMeasure (jointLaw S) ∧
    Integrable (fun x : ℝ => x) (inputLaw S) ∧
    Integrable (fun x : ℝ => x^2) (inputLaw S) ∧
    (∫ x, x ∂inputLaw S) = muVal S ∧
    (∫ x, x^2 ∂inputLaw S) = qVal S / 3 ∧
    (∫ x, (x - muVal S)^2 ∂inputLaw S) = vVal S ∧
    ∀ z : Config, Integrable (firstError z) (jointLaw S) ∧
      Integrable (secondError z) (jointLaw S) ∧
      ∀ I : ℝ, Integrable (reconstruction I z) (jointLaw S)

def SymmetryTarget : Prop :=
  ∀ p, Admissible p → ∀ z, loss p (flipWeights z) = loss p z ∧
    loss p z = p.I * loss (dual p) (exchangeFeatures z)

/-- I. The topology is the ordinary product topology on the four physical coordinates. -/
def AttainmentTarget : Prop :=
  ∀ p, Admissible p →
    (∃ z, Winner p z) ∧
    IsCompact (coords '' {z | loss p z ≤ axisValue p.S p.I}) ∧
    (∃ z, axisFamily p.S p.I z) ∧
    (∀ z, Axis z → axisValue p.S p.I ≤ loss p z) ∧
    ∀ z, axisFamily p.S p.I z ↔ Axis z ∧ loss p z = axisValue p.S p.I

/-- Physical stationarity is the reference semantics of a candidate.
The cleared 72-system construction will have to realize this predicate. -/
def Candidate (p : Parameters) (z : Config) : Prop :=
  ¬ Axis z ∧
  HasDerivAt (fun w => loss p {z with w₁ := w}) 0 z.w₁ ∧
  HasDerivAt (fun w => loss p {z with w₂ := w}) 0 z.w₂ ∧
  HasDerivAt (fun b => loss p {z with b₁ := b}) 0 z.b₁ ∧
  HasDerivAt (fun b => loss p {z with b₂ := b}) 0 z.b₂

def Selected (p : Parameters) (u : ℝ) : Prop :=
  u ≤ axisValue p.S p.I ∧
  (u = axisValue p.S p.I ∨ ∃ z, Candidate p z ∧ loss p z = u) ∧
  ∀ z, Candidate p z → u ≤ loss p z

def CandidateTarget : Prop :=
  HasFormula (n := 8) (fun x =>
    let p : Parameters := ⟨x 0, x 1, x 2⟩
    let z : Config := ⟨x 3, x 4, x 5, x 6⟩
    Admissible p ∧ Candidate p z ∧ loss p z = x 7) ∧
  ∀ p, Admissible p →
    (∀ u, Selected p u ↔ MinimumAt p u) ∧
    ∀ u, Selected p u → ∀ z, Winner p z ↔
      (Candidate p z ∧ loss p z = u) ∨ (u = axisValue p.S p.I ∧ axisFamily p.S p.I z)

def AxisCount (p : Parameters) : ℕ :=
  by
    classical
    exact if MinimumAt p (axisValue p.S p.I) then (if p.I = 1 then 2 else 1) else 0

/-- II. Finiteness is explicit because ncard alone cannot rule out infinite sets. -/
def WinnerTarget : Prop :=
  CandidateTarget ∧ ∀ p, Admissible p →
    (∃! m, MinimumAt p m) ∧ (winners p).Finite ∧ (representatives p).Finite ∧
    (∀ z, Winner p z → ¬ Axis z →
      z.w₁ * z.w₂ < 0 ∧ 0 < z.b₁ ∧ 0 < z.b₂ ∧
      (|z.w₁| = |z.w₂| → p.I = 1) ∧
      ∃! y, Representative p y ∧ SameOrbit y z) ∧
    (representatives p).ncard ≤ 640 ∧
    (winners p).ncard = 2 * ((representatives p).ncard + AxisCount p) ∧
    (winners p).ncard ≤ 1284

def quotientSet (S I : ℝ) : Set ℝ :=
  {r | ∃ z, ¬ Axis z ∧ r = (axisValue S I - loss ⟨S,I,0⟩ z) / (2 * (z.w₁*z.w₂)^2)}

def participationSet (S : ℝ) : Set ℝ :=
  {r | ∃ z, ¬ Axis z ∧
    (∫ xy, secondError z xy ∂jointLaw S) < vVal S ∧
    r = (∫ xy, firstError z xy ∂jointLaw S) /
        (vVal S - ∫ xy, secondError z xy ∂jointLaw S)}

def AtCut (S I c : ℝ) : Prop :=
  MinimumAt ⟨S,I,c⟩ (axisValue S I) ∧
  (∀ z, ¬ Axis z → (Winner ⟨S,I,c⟩ z ↔
    (axisValue S I - loss ⟨S,I,0⟩ z) / (2 * (z.w₁*z.w₂)^2) = c)) ∧
  (∀ z, Winner ⟨S,I,c⟩ z → ¬ Axis z →
    ∀ l : ℝ, 0 < l → l < c → ∀ y, Winner ⟨S,I,l⟩ y →
      |z.w₁*z.w₂| ≤ |y.w₁*y.w₂|) ∧
  (¬ Coexistence ⟨S,I,c⟩ →
    (I ≤ 1 → c ≤ (I - qVal S)*vVal S/2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ l : ℝ, 0 < l → c-δ < l → l < c → ∀ z, Winner ⟨S,I,l⟩ z →
        ∃ a, axisFamily S I a ∧ configDistSq z a < ε^2)

def CutSpec (S I c : ℝ) : Prop :=
  Cut S I c ∧ c < axisValue S I ∧ Cut S (1/I) (c/I) ∧
  (quotientSet S I).Nonempty ∧ BddAbove (quotientSet S I) ∧
  c = max 0 (sSup (quotientSet S I)) ∧
  (0 < c → AtCut S I c) ∧
  ∀ l : ℝ, 0 < l →
    (Superposition ⟨S,I,l⟩ ↔ l < c) ∧
    (c ≤ l → MinimumAt ⟨S,I,l⟩ (axisValue S I)) ∧
    (c < l → ∀ z, Winner ⟨S,I,l⟩ z ↔ axisFamily S I z)

def ParticipationTarget : Prop :=
  ∀ S : ℝ, 0 < S → S < 1 →
    let j₀ := sInf (participationSet S)
    (participationSet S).Nonempty ∧ BddBelow (participationSet S) ∧
    0 < j₀ ∧ j₀ < 1 ∧
    min (1/4) ((qVal S)^2 / (54*vVal S) * (1 - Real.sqrt 2/9)) ≤ j₀ ∧
    (∀ I c, 0 < I → Cut S I c → (0 < c ↔ j₀ < min I (1/I))) ∧
    ∀ c, Cut S 1 c → qVal S * S^4 * (1/3 + qVal S/4) ≤ c

/-- III. Uniqueness is for the cut relation alone, before the extra conclusions. -/
def DisappearanceTarget : Prop :=
  ParticipationTarget ∧ ∀ S I, RayDomain S I →
    (∃! c, Cut S I c) ∧ ∀ c, Cut S I c → CutSpec S I c

/-- IV. Quantifier-free descriptions for real parameters and effective
selection on finite input data are separate requirements. -/
def DiagramTarget : Prop :=
  GraphDescription ∧ CodeAdequacy ∧ PointProcedure ∧ RayProcedure ∧
  ∀ p, Admissible p → (∃ f, HasPhase p f) ∧
    ∀ f, HasPhase p f → f.labels.length = (representatives p).ncard

/-- The goal for 9.19. Defining the proposition supplies no proof of it. -/
def MasterStatement : Prop :=
  ProbabilityTarget ∧ SymmetryTarget ∧ AttainmentTarget ∧ WinnerTarget ∧
    DisappearanceTarget ∧ DiagramTarget

end
end MaisO51
