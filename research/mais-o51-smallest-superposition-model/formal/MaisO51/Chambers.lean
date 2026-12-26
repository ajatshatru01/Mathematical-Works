import MaisO51.Moments

/-! The twelve signed scalar chambers and first derivatives at all their seams. -/
namespace MaisO51
open Filter Topology
noncomputable section

structure CornerCode where
  origin : Bool
  signal : Bool
  cross : Bool
  both : Bool
  deriving DecidableEq

def positiveCodes : List CornerCode :=
  [⟨false,false,false,false⟩, ⟨false,false,false,true⟩, ⟨false,false,true,true⟩,
   ⟨false,true,false,true⟩, ⟨false,true,true,true⟩, ⟨true,true,true,true⟩]

def negativeCodes : List CornerCode :=
  [⟨false,false,false,false⟩, ⟨false,true,false,false⟩, ⟨false,true,false,true⟩,
   ⟨true,true,false,false⟩, ⟨true,true,false,true⟩, ⟨true,true,true,true⟩]

theorem twelve_codes :
    positiveCodes.Nodup ∧ negativeCodes.Nodup ∧
    positiveCodes.length = 6 ∧ negativeCodes.length = 6 := by decide

def closedSide (e : Bool) (s : ℝ) : Prop := if e then 0 ≤ s else s ≤ 0

def closedChamber (c : CornerCode) (a z b : ℝ) : Prop :=
  closedSide c.origin b ∧ closedSide c.signal (b+a) ∧
  closedSide c.cross (b+z) ∧ closedSide c.both (b+a+z)

def signedCodes (z : ℝ) : List CornerCode :=
  if 0 < z then positiveCodes else negativeCodes

theorem closedSide_order {e d : Bool} {u v : ℝ} (hu : closedSide e u)
    (hv : closedSide d v) (h : u < v) : e = true → d = true := by
  rintro rfl
  cases d
  · simp [closedSide] at hu hv
    linarith
  · rfl

theorem positive_order :
    ∀ i j k l : Bool, (i = true → j = true) → (i = true → k = true) →
      (j = true → l = true) → (k = true → l = true) →
      (⟨i,j,k,l⟩ : CornerCode) ∈ positiveCodes := by decide

theorem negative_order :
    ∀ i j k l : Bool, (k = true → i = true) → (k = true → l = true) →
      (i = true → j = true) → (l = true → j = true) →
      (⟨i,j,k,l⟩ : CornerCode) ∈ negativeCodes := by decide

variable {a z b S : ℝ} {c : CornerCode}

theorem chamber_listed (ha : 0 < a) (hz : z ≠ 0) (h : closedChamber c a z b) :
    c ∈ signedCodes z := by
  obtain ⟨hi,hj,hk,hl⟩ := h
  unfold signedCodes
  split
  · rename_i h
    exact positive_order _ _ _ _ (closedSide_order hi hj (by linarith))
      (closedSide_order hi hk (by linarith)) (closedSide_order hj hl (by linarith))
      (closedSide_order hk hl (by linarith))
  · rename_i h
    have hn : z < 0 := lt_of_le_of_ne (le_of_not_gt h) hz
    exact negative_order _ _ _ _ (closedSide_order hk hi (by linarith))
      (closedSide_order hk hl (by linarith)) (closedSide_order hi hj (by linarith))
      (closedSide_order hl hj (by linarith))

theorem chamber_cover (ha : 0 < a) (hz : z ≠ 0) (b : ℝ) :
    ∃ c ∈ signedCodes z, closedChamber c a z b := by
  have choose (t : ℝ) : closedSide (decide (0 ≤ t)) t := by
    by_cases h : 0 ≤ t
    · simp [closedSide, h]
    · simp [closedSide, h, le_of_not_ge h]
  let d : CornerCode := ⟨decide (0 ≤ b), decide (0 ≤ b+a), decide (0 ≤ b+z), decide (0 ≤ b+a+z)⟩
  have h : closedChamber d a z b := ⟨choose _, choose _, choose _, choose _⟩
  exact ⟨d, chamber_listed ha hz h, h⟩

def codeAt (c : CornerCode) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => c.origin
  | 1 => c.signal
  | 2 => c.cross
  | _ => c.both

def branchPower (e : Bool) (n : ℕ) (s : ℝ) : ℝ := if e then s^n else 0

def branchTable (c : CornerCode) : PowerTable := fun i => branchPower (codeAt c i)

theorem branch_deriv (e : Bool) (n : ℕ) (s : ℝ) :
    HasDerivAt (branchPower e (n+2)) (((n+2 : ℕ) : ℝ) * branchPower e (n+1) s) s := by
  cases e
  · simpa [branchPower] using hasDerivAt_const s (0 : ℝ)
  · simpa [branchPower] using (hasDerivAt_id' s).pow (n+2)

theorem branch_rule (c : CornerCode) : PowerRule (branchTable c) :=
  fun i n s => branch_deriv (codeAt c i) n s

theorem branch_value {e : Bool} {s : ℝ} (h : closedSide e s) (n : ℕ) :
    branchPower e (n+1) s = truncPow (n+1) s := by
  cases e
  · change s ≤ 0 at h
    simp [branchPower, truncPow, relu, max_eq_right h]
  · change 0 ≤ s at h
    simp [branchPower, truncPow, relu, max_eq_left h]

abbrev ScalarPoint := ℝ × ℝ × ℝ

/-- A common value and a common total derivative, with C¹ regularity on both sides. -/
def FirstOrderMatch (x : ScalarPoint) (f g : ScalarPoint → ℝ) : Prop :=
  f x = g x ∧ ContDiffAt ℝ 1 f x ∧ ContDiffAt ℝ 1 g x ∧
  ∃ d : ScalarPoint →L[ℝ] ℝ, HasFDerivAt f d x ∧ HasFDerivAt g d x

variable {x : ScalarPoint} {f g u v : ScalarPoint → ℝ}

theorem match_self (hc : ContDiffAt ℝ 1 f x) : FirstOrderMatch x f f := by
  have hd := (hc.differentiableAt le_rfl).hasFDerivAt
  exact ⟨rfl,hc,hc,_,hd,hd⟩

theorem match_add (h : FirstOrderMatch x f g) (k : FirstOrderMatch x u v) :
    FirstOrderMatch x (fun y => f y + u y) (fun y => g y + v y) := by
  obtain ⟨he,hf,hg,_,hd,hd'⟩ := h
  obtain ⟨ke,hu,hv,_,kd,kd'⟩ := k
  exact ⟨by simp only [he,ke],hf.add hu,hg.add hv,_,hd.add kd,hd'.add kd'⟩

theorem match_sub (h : FirstOrderMatch x f g) (k : FirstOrderMatch x u v) :
    FirstOrderMatch x (fun y => f y - u y) (fun y => g y - v y) := by
  obtain ⟨he,hf,hg,_,hd,hd'⟩ := h
  obtain ⟨ke,hu,hv,_,kd,kd'⟩ := k
  exact ⟨by simp only [he,ke],hf.sub hu,hg.sub hv,_,hd.sub kd,hd'.sub kd'⟩

theorem match_mul (h : FirstOrderMatch x f g) (k : FirstOrderMatch x u v) :
    FirstOrderMatch x (fun y => f y * u y) (fun y => g y * v y) := by
  obtain ⟨he,hf,hg,_,hd,hd'⟩ := h
  obtain ⟨ke,hu,hv,_,kd,kd'⟩ := k
  refine ⟨by simp only [he,ke],hf.mul hu,hg.mul hv,_,hd.mul kd,?_⟩
  rw [he,ke]
  exact hd'.mul kd'

theorem match_div (h : FirstOrderMatch x f g) (hc : ContDiffAt ℝ 1 u x) (hn : u x ≠ 0) :
    FirstOrderMatch x (fun y => f y / u y) (fun y => g y / u y) := by
  simp only [div_eq_mul_inv]
  exact match_mul h (match_self (hc.inv hn))

theorem match_power {e : Bool} (n : ℕ) (hc : ContDiffAt ℝ 1 f x) (he : closedSide e (f x)) :
    FirstOrderMatch x (fun y => branchPower e (n+2) (f y)) (fun y => truncPow (n+2) (f y)) := by
  have hb : ContDiff ℝ 1 (branchPower e (n+2)) := by
    cases e
    · exact contDiff_const
    · exact contDiff_id.pow _
  have hd := (hc.differentiableAt le_rfl).hasFDerivAt
  have h := (branch_deriv e n (f x)).comp_hasFDerivAt x hd
  rw [branch_value he n] at h
  exact ⟨branch_value he (n+1),hb.contDiffAt.comp x hc,(trunc_C1 n).contDiffAt.comp x hc,
    _,h,(trunc_deriv n (f x)).comp_hasFDerivAt x hd⟩

def chamberLoss (S : ℝ) (c : CornerCode) (x : ScalarPoint) : ℝ :=
  lossFormula (branchTable c) S x.1 x.2.1 x.2.2

def scalarAt (S : ℝ) (x : ScalarPoint) : ℝ := scalarLoss S x.1 x.2.1 x.2.2

theorem formula_match (S : ℝ) (ha : x.1 ≠ 0) (hz : x.2.1 ≠ 0)
    (h : closedChamber c x.1 x.2.1 x.2.2) :
    FirstOrderMatch x (fun y => momentFormula (branchTable c) S y.1 y.2.1 y.2.2)
      (fun y => momentFormula truncatedTable S y.1 y.2.1 y.2.2) ∧
    FirstOrderMatch x (fun y => momentSlope (branchTable c) S y.1 y.2.1 y.2.2)
      (fun y => momentSlope truncatedTable S y.1 y.2.1 y.2.2) := by
  have hi : ContDiffAt ℝ 1 id x := contDiffAt_id
  have A := hi.fst
  have Z := hi.snd.fst
  have B := hi.snd.snd
  have p₀ (n : ℕ) := match_power n B h.1
  have p₁ (n : ℕ) := match_power n (B.add A) h.2.1
  have p₂ (n : ℕ) := match_power n (B.add Z) h.2.2.1
  have p₃ (n : ℕ) := match_power n ((B.add A).add Z) h.2.2.2
  have k (d : ℝ) := match_self (x := x) (contDiffAt_const (c := d))
  have scale (d m : ℝ) (hm : m ≠ 0) :=
    match_div (k d) ((contDiffAt_const (c := m)).mul Z) (mul_ne_zero hm hz)
  have sq := match_add (match_sub (match_sub (p₃ 2) (p₁ 2)) (p₂ 2)) (p₀ 2)
  have edge := match_sub (p₁ 1) (p₀ 1)
  have q := scale (qVal S^2) 12 (by norm_num)
  have r := k (S*qVal S/3)
  constructor
  · exact match_add (match_add (match_add (match_mul (k (S^2)) (p₀ 0))
      (match_mul r (match_div edge A ha)))
      (match_mul (scale (S*qVal S) 3 (by norm_num)) (match_sub (p₂ 1) (p₀ 1))))
      (match_mul q (match_div sq A ha))
  · have dsq := match_sub (match_mul (k 4) (p₃ 1)) (match_mul (k 4) (p₁ 1))
    have dEdge := match_mul (k 3) (p₁ 0)
    have quotient {f g u v : ScalarPoint → ℝ} (d : FirstOrderMatch x f g)
        (w : FirstOrderMatch x u v) :=
      match_div (match_sub (match_mul d (match_self A)) w) (A.pow 2) (pow_ne_zero 2 ha)
    exact match_add (match_mul r (quotient dEdge edge)) (match_mul q (quotient dsq sq))

theorem chamber_match (h0 : 0 < S) (h1 : S < 1) (ha : x.1 ≠ 0) (hz : x.2.1 ≠ 0)
    (h : closedChamber c x.1 x.2.1 x.2.2) : FirstOrderMatch x (chamberLoss S c) (scalarAt S) := by
  obtain ⟨hm,hd⟩ := formula_match S ha hz h
  have hh := match_sub (match_add (match_self (contDiffAt_const (c := qVal S / 3))) hm) hd
  have he : scalarAt S =ᶠ[𝓝 x] (fun y => lossFormula truncatedTable S y.1 y.2.1 y.2.2) := by
    have ea : ∀ᶠ y in 𝓝 x, y.1 ≠ 0 := continuous_fst.continuousAt.eventually_ne ha
    have ez : ∀ᶠ y in 𝓝 x, y.2.1 ≠ 0 := continuous_snd.fst.continuousAt.eventually_ne hz
    filter_upwards [ea, ez] with y hy hy'
    exact scalar_formula h0 h1 hy hy' _
  obtain ⟨hv,hc,ht,d,hf,hg⟩ := hh
  exact ⟨hv.trans he.eq_of_nhds.symm,hc,ht.congr_of_eventuallyEq he,d,hf,
    hg.congr_of_eventuallyEq he⟩

theorem chamber_prediction (h0 : 0 < S) (h1 : S < 1) (ha : a ≠ 0) (hz : z ≠ 0)
    (h : closedChamber c a z b) :
    momentFormula (branchTable c) S a z b = predictionMoment S a z b ∧
    HasDerivAt (fun t => momentFormula (branchTable c) S t z b) (2 * crossMoment S a z b) a := by
  obtain ⟨hm,hd⟩ := formula_match (x := (a,z,b)) S ha hz h
  rw [prediction_formula h0 h1 ha hz, cross_formula h0 h1 ha hz]
  have he : momentSlope (branchTable c) S a z b = momentSlope truncatedTable S a z b := hd.1
  rw [← he]
  exact ⟨hm.1,momentFormula_deriv (branch_rule c) ha S z b⟩

theorem closed_extensions (h0 : 0 < S) (h1 : S < 1) (ha : 0 < x.1) (hz : x.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (scalarAt S) x ∧
    (∃ c ∈ signedCodes x.2.1, closedChamber c x.1 x.2.1 x.2.2) ∧
    ∀ c, closedChamber c x.1 x.2.1 x.2.2 →
      c ∈ signedCodes x.2.1 ∧ FirstOrderMatch x (chamberLoss S c) (scalarAt S) := by
  obtain ⟨d,hd,hx⟩ := chamber_cover ha hz x.2.2
  exact ⟨(chamber_match h0 h1 ha.ne' hz hx).2.2.1, ⟨d,hd,hx⟩,
    fun _ h => ⟨chamber_listed ha hz h, chamber_match h0 h1 ha.ne' hz h⟩⟩

theorem seam_agreement (h0 : 0 < S) (h1 : S < 1) (ha : 0 < x.1) (hz : x.2.1 ≠ 0)
    {d : CornerCode} (hc : closedChamber c x.1 x.2.1 x.2.2)
    (hd : closedChamber d x.1 x.2.1 x.2.2) :
    chamberLoss S c x = chamberLoss S d x ∧
    fderiv ℝ (chamberLoss S c) x = fderiv ℝ (chamberLoss S d) x := by
  obtain ⟨hv,_,_,_,hf,hg⟩ := chamber_match h0 h1 ha.ne' hz hc
  obtain ⟨hv',_,_,_,hf',hg'⟩ := chamber_match h0 h1 ha.ne' hz hd
  exact ⟨hv.trans hv'.symm, hf.fderiv.trans ((hg.unique hg').trans hf'.fderiv.symm)⟩

theorem positive_double_seam (ha : 0 < a) (i j : Bool) :
    closedChamber ⟨false,i,j,true⟩ a a (-a) := by
  cases i <;> cases j <;> simp [closedChamber, closedSide, ha.le]

theorem negative_double_seam (ha : 0 < a) (i j : Bool) :
    closedChamber ⟨i,true,false,j⟩ a (-a) 0 := by
  cases i <;> cases j <;> simp [closedChamber, closedSide, ha.le]

theorem closedSide_closed {u : ScalarPoint → ℝ} (hu : Continuous u) (e : Bool) :
    IsClosed {x | closedSide e (u x)} := by
  cases e
  · exact isClosed_le hu continuous_const
  · exact isClosed_le continuous_const hu

theorem chamber_closed (c : CornerCode) :
    IsClosed {x : ScalarPoint | closedChamber c x.1 x.2.1 x.2.2} := by
  have A : Continuous (fun x : ScalarPoint => x.1) := continuous_fst
  have Z : Continuous (fun x : ScalarPoint => x.2.1) := continuous_snd.fst
  have B : Continuous (fun x : ScalarPoint => x.2.2) := continuous_snd.snd
  exact (closedSide_closed B c.origin).inter ((closedSide_closed (B.add A) c.signal).inter
    ((closedSide_closed (B.add Z) c.cross).inter (closedSide_closed ((B.add A).add Z) c.both)))

theorem closedSide_scale (ha : 0 < a) (e : Bool) (s : ℝ) :
    closedSide e s ↔ closedSide e (a*s) := by
  cases e
  · change s ≤ 0 ↔ a*s ≤ 0
    simpa only [mul_zero] using (mul_le_mul_iff_of_pos_left (b := s) (c := 0) ha).symm
  · exact (mul_nonneg_iff_of_pos_left ha).symm

theorem second_closed_iff (ha : 0 < a) (c : CornerCode) (t z b : ℝ) :
    closedChamber c (t^2/a) z b ↔
      closedSide c.origin (a*b) ∧ closedSide c.signal (a*b+t^2) ∧
      closedSide c.cross (a*b+a*z) ∧ closedSide c.both (a*b+t^2+a*z) := by
  unfold closedChamber
  rw [closedSide_scale ha c.origin b, closedSide_scale ha c.signal (b+t^2/a),
    closedSide_scale ha c.cross (b+z), closedSide_scale ha c.both (b+t^2/a+z)]
  simp only [mul_add, mul_div_cancel₀ _ ha.ne']

#print axioms CornerCode
#print axioms positiveCodes
#print axioms negativeCodes
#print axioms twelve_codes
#print axioms closedSide
#print axioms closedChamber
#print axioms signedCodes
#print axioms closedSide_order
#print axioms positive_order
#print axioms negative_order
#print axioms chamber_listed
#print axioms chamber_cover
#print axioms codeAt
#print axioms branchPower
#print axioms branchTable
#print axioms branch_deriv
#print axioms branch_rule
#print axioms branch_value
#print axioms ScalarPoint
#print axioms FirstOrderMatch
#print axioms match_self
#print axioms match_add
#print axioms match_sub
#print axioms match_mul
#print axioms match_div
#print axioms match_power
#print axioms chamberLoss
#print axioms scalarAt
#print axioms formula_match
#print axioms chamber_match
#print axioms chamber_prediction
#print axioms closed_extensions
#print axioms seam_agreement
#print axioms positive_double_seam
#print axioms negative_double_seam
#print axioms closedSide_closed
#print axioms chamber_closed
#print axioms closedSide_scale
#print axioms second_closed_iff

end
end MaisO51
