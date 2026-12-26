import MaisO51.Model

/-! Physical phase predicates. All limits below use physical coordinates.
For off-axis sign orbits the first weight is chosen positive. -/
namespace MaisO51
noncomputable section

def Representative (p : Parameters) (z : Config) : Prop :=
  Winner p z ∧ ¬ Axis z ∧ 0 < z.w₁

def representatives (p : Parameters) : Set Config := {z | Representative p z}

def OrbitTie (p : Parameters) : Prop :=
  ∃ x y, Winner p x ∧ Winner p y ∧ ¬ SameOrbit x y

def NonaxisTie (p : Parameters) : Prop :=
  ∃ x y, Representative p x ∧ Representative p y ∧ x ≠ y

/-- false is the first output. Corner order is bias, signal, cross, both. -/
def corner (z : Config) (second : Bool) (i : Fin 4) : ℝ :=
  let b := if second then z.b₂ else z.b₁
  let a := if second then z.w₂ ^ 2 else z.w₁ ^ 2
  let t := z.w₁ * z.w₂
  match i.val with
  | 0 => b
  | 1 => b + a
  | 2 => b + t
  | _ => b + a + t

def signCode (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

def activeCorner (z : Config) (second : Bool) (i : Fin 4) : Bool :=
  decide (0 ≤ corner z second i)

structure Label where
  signs : Bool → Fin 4 → Fin 3
  order : Fin 3
  interference : Fin 3

def label (z : Config) : Label :=
  ⟨fun j i => signCode (corner z j i), signCode (z.w₁ ^ 2 - z.w₂ ^ 2),
   signCode (z.w₁ * z.w₂)⟩

/-- The list may contain repeated labels. Physical representatives must be distinct. -/
structure Phase where
  firstAxis : Bool
  secondAxis : Bool
  labels : List Label

def HasPhase (p : Parameters) (f : Phase) : Prop :=
  Admissible p ∧
  (f.firstAxis = true ↔ ∃ z, Winner p z ∧ z.w₂ = 0 ∧ z.w₁ ≠ 0) ∧
  (f.secondAxis = true ↔ ∃ z, Winner p z ∧ z.w₁ = 0 ∧ z.w₂ ≠ 0) ∧
  ∃ xs : List Config, xs.Nodup ∧ (∀ z, z ∈ xs ↔ Representative p z) ∧ xs.map label = f.labels

def configDistSq (x y : Config) : ℝ :=
  (x.w₁-y.w₁)^2 + (x.w₂-y.w₂)^2 + (x.b₁-y.b₁)^2 + (x.b₂-y.b₂)^2

def paramDistSq (p r : Parameters) : ℝ :=
  (p.S-r.S)^2 + (p.I-r.I)^2 + (p.lam-r.lam)^2

def Approaches (P : Parameters → Prop) (p : Parameters) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, Admissible r ∧ P r ∧ paramDistSq p r < ε^2

def RelativeBoundary (P : Parameters → Prop) (p : Parameters) : Prop :=
  Admissible p ∧ Approaches P p ∧ Approaches (fun r => ¬ P r) p

def Incident (P : Parameters → Prop) (p : Parameters) (x : Config) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r y, Admissible r ∧ P r ∧ Winner r y ∧
    paramDistSq p r < ε^2 ∧ configDistSq x y < ε^2

def SideLimit (p : Parameters) (right : Bool) (x : Config) (test : Config → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, ∃ y : Config,
    0 < l ∧ (if right then p.lam < l else l < p.lam) ∧ |l-p.lam| < ε ∧
    Representative ⟨p.S, p.I, l⟩ y ∧ test y ∧ configDistSq x y < ε^2

def Interface (p : Parameters) : Prop :=
  ∃ z j i, Representative p z ∧ corner z j i = 0

def ActivationChange (p : Parameters) : Prop :=
  ∃ x j i side, Representative p x ∧
    SideLimit p false x (fun y => activeCorner y j i = side) ∧
    SideLimit p true x (fun y => activeCorner y j i = !side)

def Exchange (p : Parameters) : Prop :=
  ∃ x y, Representative p x ∧ Representative p y ∧ x ≠ y ∧
    SideLimit p false x (fun _ => True) ∧ ¬ SideLimit p true x (fun _ => True) ∧
    SideLimit p true y (fun _ => True) ∧ ¬ SideLimit p false y (fun _ => True)

inductive Event
  | tie | nonaxisTie | coexistence | interfaceHit | activation | exchange | disappearance

def Occurs (e : Event) (p : Parameters) : Prop :=
  Admissible p ∧ match e with
  | .tie => OrbitTie p
  | .nonaxisTie => NonaxisTie p
  | .coexistence => Coexistence p
  | .interfaceHit => Interface p
  | .activation => ActivationChange p
  | .exchange => Exchange p
  | .disappearance => Cut p.S p.I p.lam

end
end MaisO51
