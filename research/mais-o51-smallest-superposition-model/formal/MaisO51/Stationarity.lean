import MaisO51.Chambers
import MaisO51.Attainment
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Transport stationarity through both orientations of the signed chart. -/
namespace MaisO51
open Set Filter Topology
noncomputable section

def fourZero (f : Physical → ℝ) (x : Physical) : Prop :=
  HasDerivAt (fun r => f (r, x.2.1, x.2.2.1, x.2.2.2)) 0 x.1 ∧
  HasDerivAt (fun r => f (x.1, r, x.2.2.1, x.2.2.2)) 0 x.2.1 ∧
  HasDerivAt (fun r => f (x.1, x.2.1, r, x.2.2.2)) 0 x.2.2.1 ∧
  HasDerivAt (fun r => f (x.1, x.2.1, x.2.2.1, r)) 0 x.2.2.2

variable {f : Physical → ℝ} {x : Physical} {s : ℝ} {c d : CornerCode}
  {p : Parameters} {z : Config}

theorem row_derivatives {L : Physical →L[ℝ] ℝ} (h : HasFDerivAt f L x) :
    HasDerivAt (fun r => f (r, x.2.1, x.2.2.1, x.2.2.2)) (L (1, 0, 0, 0)) x.1 ∧
    HasDerivAt (fun r => f (x.1, r, x.2.2.1, x.2.2.2)) (L (0, 1, 0, 0)) x.2.1 ∧
    HasDerivAt (fun r => f (x.1, x.2.1, r, x.2.2.2)) (L (0, 0, 1, 0)) x.2.2.1 ∧
    HasDerivAt (fun r => f (x.1, x.2.1, x.2.2.1, r)) (L (0, 0, 0, 1)) x.2.2.2 := by
  exact ⟨h.comp_hasDerivAt x.1
    ((hasDerivAt_id' x.1).prodMk ((hasDerivAt_const x.1 x.2.1).prodMk ((hasDerivAt_const x.1 x.2.2.1).prodMk (hasDerivAt_const x.1 x.2.2.2)))),
    h.comp_hasDerivAt x.2.1
    ((hasDerivAt_const x.2.1 x.1).prodMk ((hasDerivAt_id' x.2.1).prodMk ((hasDerivAt_const x.2.1 x.2.2.1).prodMk (hasDerivAt_const x.2.1 x.2.2.2)))),
    h.comp_hasDerivAt x.2.2.1
    ((hasDerivAt_const x.2.2.1 x.1).prodMk ((hasDerivAt_const x.2.2.1 x.2.1).prodMk ((hasDerivAt_id' x.2.2.1).prodMk (hasDerivAt_const x.2.2.1 x.2.2.2)))),
    h.comp_hasDerivAt x.2.2.2
    ((hasDerivAt_const x.2.2.2 x.1).prodMk ((hasDerivAt_const x.2.2.2 x.2.1).prodMk ((hasDerivAt_const x.2.2.2 x.2.2.1).prodMk (hasDerivAt_id' x.2.2.2))))⟩

theorem four_zero_iff (hf : DifferentiableAt ℝ f x) :
    fourZero f x ↔ HasFDerivAt (𝕜 := ℝ) f 0 x := by
  let L := fderiv ℝ f x
  have h : HasFDerivAt f L x := hf.hasFDerivAt
  constructor
  · rintro ⟨u₁,u₂,u₃,u₄⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := row_derivatives h
    have he : L = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      have split : v = v.1 • ((1, 0, 0, 0):Physical) +
          v.2.1 • ((0, 1, 0, 0):Physical) +
          v.2.2.1 • ((0, 0, 1, 0):Physical) +
          v.2.2.2 • ((0, 0, 0, 1):Physical) := by
        ext <;> simp
      change L v = 0
      conv_lhs => rw [split]
      simp only [map_add, map_smul, h₁.unique u₁, h₂.unique u₂, h₃.unique u₃, h₄.unique u₄, smul_zero, add_zero]
    rwa [he] at h
  · intro hz
    exact row_derivatives hz

def sheetPoint (s : ℝ) (x : Physical) : SignedPoint := ⟨s,x.1,x.2.1,x.2.2.1,x.2.2.2⟩

def JointDomain (s : ℝ) (x : Physical) : Prop :=
  (s = -1 ∨ s = 1) ∧ 0 < x.1 ∧ 0 < x.2.1

def firstInput (s : ℝ) (x : Physical) : ScalarPoint := (x.1,s*x.2.1,x.2.2.1)

def secondInput (s : ℝ) (x : Physical) : ScalarPoint := (x.2.1^2/x.1,s*x.2.1,x.2.2.2)

def jointValue (p : Parameters) (s : ℝ) (x : Physical) : ℝ :=
  scalarAt p.S (firstInput s x) + p.I * scalarAt p.S (secondInput s x) + 2*p.lam*x.2.1^2

def jointExtension (p : Parameters) (s : ℝ) (c d : CornerCode) (x : Physical) : ℝ :=
  chamberLoss p.S c (firstInput s x) + p.I * chamberLoss p.S d (secondInput s x) +
    2*p.lam*x.2.1^2

def Compatible (s : ℝ) (c d : CornerCode) (x : Physical) : Prop :=
  closedChamber c x.1 (s*x.2.1) x.2.2.1 ∧ closedChamber d (x.2.1^2/x.1) (s*x.2.1) x.2.2.2

theorem joint_cross_ne (hx : JointDomain s x) : s*x.2.1 ≠ 0 := by
  exact mul_ne_zero (by rcases hx.1 with rfl | rfl <;> norm_num) hx.2.2.ne'

theorem joint_open (hx : JointDomain s x) : ∀ᶠ y in 𝓝 x, JointDomain s y := by
  have h : ContinuousAt id x := continuousAt_id
  filter_upwards [h.fst.eventually (Ioi_mem_nhds hx.2.1),
    h.snd.fst.eventually (Ioi_mem_nhds hx.2.2)] with y ha ht
  exact ⟨hx.1,ha,ht⟩

theorem joint_cover (hx : JointDomain s x) :
    ∃ c ∈ signedCodes s, ∃ d ∈ signedCodes s, Compatible s c d x := by
  have e : signedCodes (s*x.2.1) = signedCodes s := by
    simp [signedCodes, mul_pos_iff_of_pos_right hx.2.2]
  obtain ⟨c,hc,u⟩ := chamber_cover hx.2.1 (joint_cross_ne hx) x.2.2.1
  obtain ⟨d,hd,v⟩ := chamber_cover (div_pos (pow_pos hx.2.2 2) hx.2.1)
    (joint_cross_ne hx) x.2.2.2
  rw [e] at hc hd
  exact ⟨c,hc,d,hd,u,v⟩

theorem joint_match (hp : Admissible p) (hx : JointDomain s x) (hc : Compatible s c d x) :
    jointExtension p s c d x = jointValue p s x ∧
    ContDiffAt ℝ 1 (jointExtension p s c d) x ∧ ContDiffAt ℝ 1 (jointValue p s) x ∧
    (HasFDerivAt (𝕜 := ℝ) (jointExtension p s c d) 0 x ↔ HasFDerivAt (𝕜 := ℝ) (jointValue p s) 0 x) := by
  obtain ⟨e,hf,hg,L,df,dg⟩ := chamber_match (x := firstInput s x) hp.1.1 hp.1.2.1
    hx.2.1.ne' (joint_cross_ne hx) hc.1
  obtain ⟨e',hf',hg',M,df',dg'⟩ := chamber_match (x := secondInput s x) hp.1.1 hp.1.2.1
    (div_pos (pow_pos hx.2.2 2) hx.2.1).ne' (joint_cross_ne hx) hc.2
  have i : ContDiffAt ℝ 1 id x := contDiffAt_id
  have r := (contDiffAt_const (c := s)).mul i.snd.fst
  have u : ContDiffAt ℝ 1 (firstInput s) x := i.fst.prodMk (r.prodMk i.snd.snd.fst)
  have v : ContDiffAt ℝ 1 (secondInput s) x :=
    ((i.snd.fst.pow 2).div i.fst hx.2.1.ne').prodMk (r.prodMk i.snd.snd.snd)
  have w := (contDiffAt_const (c := 2*p.lam)).mul (i.snd.fst.pow 2)
  have du := (u.differentiableAt le_rfl).hasFDerivAt
  have dv := (v.differentiableAt le_rfl).hasFDerivAt
  have dw := (w.differentiableAt le_rfl).hasFDerivAt
  have dfull := ((df.comp x du).add ((df'.comp x dv).const_mul p.I)).add dw
  have dgfull := ((dg.comp x du).add ((dg'.comp x dv).const_mul p.I)).add dw
  refine ⟨by unfold jointExtension jointValue; rw [e,e'],
    ((hf.comp x u).add ((contDiffAt_const (c := p.I)).mul (hf'.comp x v))).add w,
    ((hg.comp x u).add ((contDiffAt_const (c := p.I)).mul (hg'.comp x v))).add w, ?_⟩
  constructor
  · intro h
    rw [dfull.unique h] at dgfull
    exact dgfull
  · intro h
    rw [dgfull.unique h] at dfull
    exact dfull

theorem inverse_loss (hp : Admissible p) (hs : s = -1 ∨ s = 1) {w : Physical}
    (hw : w.1 ≠ 0) : physicalLoss p =ᶠ[𝓝 w] jointValue p s ∘ sheetInverse s := by
  filter_upwards [(continuousAt_id (x := w)).fst.eventually_ne hw] with y hy
  change y.1 ≠ 0 at hy
  have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs' : s*(s*(y.1*y.2.1)) = y.1*y.2.1 := by rw [← mul_assoc, ← sq, hs2, one_mul]
  rw [physicalLoss,loss_scalar p hp.1.1 hp.1.2.1]
  simp only [jointValue,firstInput,secondInput,scalarAt,Function.comp_apply,sheetInverse,unpack,
    hs', mul_pow, hs2, one_mul]
  rw [show y.1^2*y.2.1^2 / y.1^2 = y.2.1^2 by field_simp]
  ring

theorem oriented_chart (hp : Admissible p) (hx : JointDomain s x)
    (hz : SameOrbit (chartMap (sheetPoint s x)) z) :
    ¬ Axis z ∧ sheetInverse s (coords z) = x ∧
    ∃ g : Physical → Physical, g x = coords z ∧ DifferentiableAt ℝ g x ∧
      jointValue p s =ᶠ[𝓝 x] physicalLoss p ∘ g := by
  let g := fun y => coords (chartMap (sheetPoint s y))
  have hg : ContDiffAt ℝ 1 g x := (chart_smooth s x hx.2.1).of_le (by simp)
  have ha := (chart_range (sheetPoint s x) hx).1
  have hi : sheetInverse s (g x) = x := sheetInverse_chart (sheetPoint s x) hx
  rcases hz with rfl | rfl
  · refine ⟨ha,hi,g,rfl,hg.differentiableAt le_rfl,?_⟩
    filter_upwards [joint_open hx] with y hy
    exact (chart_loss p hp.1 (sheetPoint s y) hy).symm
  · refine ⟨by simpa [Axis,flipWeights] using ha, ?_,
      fun y => (-(g y).1,-(g y).2.1,(g y).2.2),rfl,
      (hg.fst.neg.prodMk (hg.snd.fst.neg.prodMk hg.snd.snd)).differentiableAt le_rfl,?_⟩
    · simpa [sheetInverse,g,coords,flipWeights] using hi
    · filter_upwards [joint_open hx] with y hy
      change jointValue p s y = loss p (flipWeights (chartMap (sheetPoint s y)))
      rw [loss_flip]
      exact (chart_loss p hp.1 (sheetPoint s y) hy).symm

theorem candidate_chart (hp : Admissible p) (hx : JointDomain s x)
    (hc : Compatible s c d x) (hz : SameOrbit (chartMap (sheetPoint s x)) z) :
    ContDiffAt ℝ 1 (physicalLoss p) (coords z) ∧ loss p z = jointExtension p s c d x ∧
    (Candidate p z ↔ HasFDerivAt (𝕜 := ℝ) (jointExtension p s c d) 0 x) := by
  obtain ⟨he,_,hv,hzero⟩ := joint_match hp hx hc
  obtain ⟨ha,hi,g,eg,dg,ef⟩ := oriented_chart hp hx hz
  have ei := inverse_loss hp hx.1 (w := coords z) (left_ne_zero_of_mul ha)
  have di : ContDiffAt ℝ 1 (sheetInverse s) (coords z) :=
    (sheetInverse_smooth s).contDiffAt.of_le (by simp)
  have hv' : ContDiffAt ℝ 1 (jointValue p s) (sheetInverse s (coords z)) := hi.symm ▸ hv
  have dw := (hv'.comp (coords z) di).congr_of_eventuallyEq ei
  refine ⟨dw,?_,?_⟩
  · change physicalLoss p (coords z) = _
    rw [ei.eq_of_nhds,Function.comp_apply,hi,he]
  · change (¬ Axis z ∧ fourZero (physicalLoss p) (coords z)) ↔ _
    rw [and_iff_right ha,four_zero_iff (dw.differentiableAt le_rfl),hzero]
    constructor
    · intro h
      rw [← eg] at h
      have t := h.comp x dg.hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at t
      exact t.congr_of_eventuallyEq ef
    · intro h
      rw [← hi] at h
      have t := h.comp (coords z) (di.differentiableAt le_rfl).hasFDerivAt
      rw [ContinuousLinearMap.zero_comp] at t
      exact t.congr_of_eventuallyEq ei

theorem off_axis_smooth (hp : Admissible p) (hz : ¬ Axis z) :
    ContDiffAt ℝ 1 (physicalLoss p) (coords z) := by
  let y := chartCoords z
  have hx : JointDomain y.σ (y.a,y.t,y.b₁,y.b₂) := (chart_valid_iff z).mpr hz
  obtain ⟨_,_,_,_,hc⟩ := joint_cover hx
  exact (candidate_chart hp hx hc (chart_orbit z hz)).1

theorem winner_candidate (hp : Admissible p) (hz : ¬ Axis z) (hw : Winner p z) :
    Candidate p z := by
  have h : IsLocalMin (physicalLoss p) (coords z) := Eventually.of_forall fun y => hw (unpack y)
  have df := (off_axis_smooth hp hz).differentiableAt le_rfl
  refine ⟨hz,(four_zero_iff df).mpr ?_⟩
  rw [← h.fderiv_eq_zero]
  exact df.hasFDerivAt

#print axioms fourZero
#print axioms row_derivatives
#print axioms four_zero_iff
#print axioms sheetPoint
#print axioms JointDomain
#print axioms firstInput
#print axioms secondInput
#print axioms jointValue
#print axioms jointExtension
#print axioms Compatible
#print axioms joint_cross_ne
#print axioms joint_open
#print axioms joint_cover
#print axioms joint_match
#print axioms inverse_loss
#print axioms oriented_chart
#print axioms candidate_chart
#print axioms off_axis_smooth
#print axioms winner_candidate

end
end MaisO51
