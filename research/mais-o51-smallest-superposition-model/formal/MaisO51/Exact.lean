import MaisO51.Phases
import Mathlib.Computability.Partrec
import Mathlib.RingTheory.Algebraic.Basic

/-! Finite output contracts, independent of a choice of elimination algorithm.
An integer is encoded by a difference of naturals. No constructor can hide
a real coefficient, predicate oracle or arbitrary real-valued function. -/
namespace MaisO51
noncomputable section

abbrev ZCode := ℕ × ℕ
abbrev QCode := ZCode × ℕ
abbrev AlgCode := List ZCode × QCode × QCode

def intReal (i : ZCode) : ℝ := (i.1 : ℝ) - i.2

def ratReal (r : QCode) : ℝ := intReal r.1 / ((r.2 : ℝ) + 1)

/-- Coefficients in increasing order, followed by rational open endpoints. -/
def rootOf (c : AlgCode) (x : ℝ) : Prop :=
  ratReal c.2.1 < x ∧ x < ratReal c.2.2 ∧
  c.1.foldr (fun i y => intReal i + x*y) (0 : ℝ) = 0

def Represents (c : AlgCode) (x : ℝ) : Prop :=
  rootOf c x ∧ ∀ y, rootOf c y → y = x

def CodeAdequacy : Prop :=
  ∀ x : ℝ, IsAlgebraic ℚ x ↔ ∃ c : AlgCode, Represents c x

/-- Quantifier-free descriptions over the ordered ring of reals. -/
inductive Term (n : ℕ)
  | var : Fin n → Term n
  | int : ZCode → Term n
  | plus : Term n → Term n → Term n
  | times : Term n → Term n → Term n

def evalTerm {n : ℕ} (x : Fin n → ℝ) : Term n → ℝ
  | .var i => x i
  | .int z => intReal z
  | .plus l r => evalTerm x l + evalTerm x r
  | .times l r => evalTerm x l * evalTerm x r

inductive Formula (n : ℕ)
  | le : Term n → Term n → Formula n
  | neg : Formula n → Formula n
  | both : Formula n → Formula n → Formula n

def Holds {n : ℕ} (x : Fin n → ℝ) : Formula n → Prop
  | .le l r => evalTerm x l ≤ evalTerm x r
  | .neg f => ¬ Holds x f
  | .both f g => Holds x f ∧ Holds x g

def HasFormula {n : ℕ} (P : (Fin n → ℝ) → Prop) : Prop :=
  ∃ f : Formula n, ∀ x, Holds x f ↔ P x

def readParam (x : Fin 3 → ℝ) : Parameters := ⟨x 0, x 1, x 2⟩

def GraphDescription : Prop :=
  HasFormula (n := 4) (fun x =>
    let p : Parameters := ⟨x 0, x 1, x 2⟩
    Admissible p ∧ MinimumAt p (x 3)) ∧
  HasFormula (n := 7) (fun x =>
    let p : Parameters := ⟨x 0, x 1, x 2⟩
    Admissible p ∧ Winner p ⟨x 3, x 4, x 5, x 6⟩) ∧
  HasFormula (n := 3) (fun x => RayDomain (x 0) (x 1) ∧ Cut (x 0) (x 1) (x 2)) ∧
  (∀ e, HasFormula (fun x => Occurs e (readParam x)) ∧
    HasFormula (fun x => RelativeBoundary (Occurs e) (readParam x))) ∧
  (∀ f, HasFormula (fun x => HasPhase (readParam x) f) ∧
    HasFormula (fun x => RelativeBoundary (fun p => HasPhase p f) (readParam x)) ∧
    HasFormula (n := 7) (fun x => Incident (fun p => HasPhase p f)
      ⟨x 0, x 1, x 2⟩ ⟨x 3, x 4, x 5, x 6⟩))

abbrev ConfigCode := AlgCode × AlgCode × AlgCode × AlgCode
abbrev PointInput := AlgCode × AlgCode × AlgCode
abbrev PointOutput := AlgCode × AlgCode × List (ConfigCode × List ℕ) × List Bool

def EncodesConfig (c : ConfigCode) (z : Config) : Prop :=
  Represents c.1 z.w₁ ∧ Represents c.2.1 z.w₂ ∧
  Represents c.2.2.1 z.b₁ ∧ Represents c.2.2.2 z.b₂

def encodeLabel (z : Config) : List ℕ :=
  let f := label z
  [f.order.val, f.interference.val] ++
  List.ofFn (fun i => (f.signs false i).val) ++ List.ofFn (fun i => (f.signs true i).val)

def events : List Event :=
  [.tie, .nonaxisTie, .coexistence, .interfaceHit, .activation, .exchange, .disappearance]

def PointCorrect (p : Parameters) (out : PointOutput) : Prop :=
  (∃ m, Represents out.1 m ∧ MinimumAt p m) ∧
  (∃ c, Represents out.2.1 c ∧ Cut p.S p.I c) ∧
  (∃ zs : List Config, zs.Nodup ∧ (∀ z, z ∈ zs ↔ Winner p z) ∧
    List.Forall₂ (fun item z => EncodesConfig item.1 z ∧ item.2 = encodeLabel z)
      out.2.2.1 zs) ∧
  List.Forall₂ (fun flag e => (flag = true ↔ Occurs e p)) out.2.2.2 events

-- The output is a nested product of lists of primitive codes.
set_option synthInstance.maxSize 1024 in
def PointProcedure : Prop :=
  ∃ solve : PointInput → PointOutput, Computable solve ∧
    ∀ (input : PointInput) (p : Parameters), Admissible p →
      Represents input.1 p.S → Represents input.2.1 p.I →
      Represents input.2.2 p.lam → PointCorrect p (solve input)

/-- A sector is the open component of a positive non-cut sample. -/
def sector (cuts : List ℝ) (l : ℝ) : Set ℝ :=
  {r | 0 < r ∧ r ∉ cuts ∧ ∀ c ∈ cuts, (r < c ↔ l < c)}

/-- Prefix tokens have fixed arities, with two payload naturals for an integer. -/
def termCode {n : ℕ} : Term n → List ℕ
  | .var i => [0, i.val]
  | .int z => [1, z.1, z.2]
  | .plus l r => 2 :: (termCode l ++ termCode r)
  | .times l r => 3 :: (termCode l ++ termCode r)

def formulaCode {n : ℕ} : Formula n → List ℕ
  | .le l r => 4 :: (termCode l ++ termCode r)
  | .neg f => 5 :: formulaCode f
  | .both f g => 6 :: (formulaCode f ++ formulaCode g)

abbrev SectorCode := AlgCode × List Bool × List (List ℕ × List ℕ)
abbrev RayOutput := List (AlgCode × PointOutput) × List SectorCode

/-- Each branch encodes its entire graph (penalty, minimum, four physical
coordinates), plus a constant label. This contract is only for algebraic S,I. -/
def BranchCorrect (S I : ℝ) (U : Set ℝ) (row : List ℕ × List ℕ) (g : ℝ → Config) : Prop :=
  ContinuousOn (fun l => coords (g l)) U ∧
  (∀ l ∈ U, row.1 = encodeLabel (g l)) ∧
  ∃ f : Formula 6, row.2 = formulaCode f ∧ ∀ x : Fin 6 → ℝ,
    Holds x f ↔ x 0 ∈ U ∧ MinimumAt ⟨S,I,x 0⟩ (x 1) ∧
      g (x 0) = ⟨x 2, x 3, x 4, x 5⟩

def SectorCorrect (S I : ℝ) (cuts : List ℝ) (row : SectorCode) (l : ℝ) : Prop :=
  let U := sector cuts l
  Represents row.1 l ∧ 0 < l ∧ l ∉ cuts ∧
  (∀ r ∈ U, List.Forall₂ (fun flag e => (flag = true ↔ Occurs e ⟨S,I,r⟩)) row.2.1 events) ∧
  ∃ branches : List (ℝ → Config), List.Forall₂ (BranchCorrect S I U) row.2.2 branches ∧
    ∀ r ∈ U, (branches.map (fun g => g r)).Nodup ∧
      ∀ z, z ∈ branches.map (fun g => g r) ↔ Winner ⟨S,I,r⟩ z

/-- Sections carry point outputs. There is exactly one ordered sector
sample in each complementary interval, including the unbounded tail. -/
def RayCorrect (S I : ℝ) (out : RayOutput) : Prop :=
  ∃ cuts samples : List ℝ,
    List.Forall₂ (fun (row : AlgCode × PointOutput) c =>
      Represents row.1 c ∧ PointCorrect ⟨S,I,c⟩ row.2) out.1 cuts ∧
    cuts.Pairwise (· < ·) ∧ (∀ c ∈ cuts, 0 < c) ∧
    (∀ c, 0 < c → Cut S I c → c ∈ cuts) ∧
    List.Forall₂ (SectorCorrect S I cuts) out.2 samples ∧
    samples.Pairwise (· < ·) ∧ samples.length = cuts.length + 1 ∧
    ∀ l : ℝ, 0 < l → l ∉ cuts → ∃! r, r ∈ samples ∧ l ∈ sector cuts r

set_option synthInstance.maxSize 1024 in
def RayProcedure : Prop :=
  ∃ partition : AlgCode × AlgCode → RayOutput, Computable partition ∧
    ∀ (input : AlgCode × AlgCode) (S I : ℝ), RayDomain S I →
      Represents input.1 S → Represents input.2 I → RayCorrect S I (partition input)

end
end MaisO51
