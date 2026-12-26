import MaisO51.CoCount

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def lowAt (l : ℝ) : Parameters := ⟨3/10,99999/100000,l⟩
def lowAxis : ℝ := 4433289/40000000
def lowRootPoly (f : ℝ) := 126*f^2/25 + 318*f/25 - 147/50
def lowPenalty (f : ℝ) :=
  (49*f^3/2000 - 1029*f^2/40000 - 441*f/20000 + 27929069/1200000000)*5/7

def lowAff (l d h : ℝ) :=
  28*l/15 - 2401*d^4*h^8/1440000 - 72410387*d^3*h^4/4000000000 +
  343*d^2*h^5/6000 - 4459*d^2*h^4/120000 + 21723312642479*d^2/400000000000000 -
  343*d*h^4/4500 + 31033023*d*h/100000000 - 403429299*d/2000000000 -
  49*h^3/750 + 133*h^2/300 - 1729*h/3000 + 168578431/900000000

theorem low_axis_value : axisValue (3/10) (99999/100000) = lowAxis := by
  norm_num [axisValue,lowAxis,qVal,vVal,muVal]

theorem low_aff_eq {d : ℝ} (hd : 0 < d) (l h : ℝ) :
    shapeAffine (lowAt l) d h lowAxis = d^2 * lowAff l d h := by
  norm_num [shapeAffine,lowAt,lowAxis,shapeC,qVal,chartA,chartB,commonA,commonB,
    affineA,affineB,rowVariance,offset,lowAff]
  field_simp
  ring_nf
  exact Or.inl trivial

theorem low_mono : StrictMonoOn lowRootPoly (Icc (0:ℝ) 1) := by
  intro x hx y _ h
  unfold lowRootPoly
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+y by linarith [hx.1])]

theorem low_root : ∃! f ∈ Icc (0:ℝ) 1, lowRootPoly f = 0 := by
  have hc : Continuous lowRootPoly := by unfold lowRootPoly; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Icc (lowRootPoly 0) (lowRootPoly 1) by norm_num [lowRootPoly])
  refine ⟨x,⟨hx,he⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact low_mono.injOn hy hx (ey.trans he.symm)

theorem low_bounds {f : ℝ} (hf : f ∈ Icc (0:ℝ) 1) (he : lowRootPoly f = 0) :
    f ∈ Ioo (21313319/100000000:ℝ) (21313320/100000000) ∧
    lowPenalty f ∈ Ioo (63/5000:ℝ) (3989867/240000000) := by
  have a : 21313319/100000000 < f := by
    apply lt_of_not_ge
    intro hn
    have e := low_mono.monotoneOn hf (by norm_num) hn
    rw [he] at e
    norm_num [lowRootPoly] at e
  have b : f < 21313320/100000000 := by
    apply lt_of_not_ge
    intro hn
    have e := low_mono.monotoneOn (by norm_num) hf hn
    rw [he] at e
    norm_num [lowRootPoly] at e
  refine ⟨⟨a,b⟩,?_⟩
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21313319/100000000) a.le 2
  have q := pow_le_pow_left₀ hf.1 b.le 2
  have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21313319/100000000) a.le 3
  have s := pow_le_pow_left₀ hf.1 b.le 3
  unfold lowPenalty
  constructor <;> linarith

theorem low_tangent {f : ℝ} (he : lowRootPoly f = 0) (l x : ℝ) :
    lowAff l 0 (1-x) = 28/15*(l-lowPenalty f) +
      7*(f-x)^2*(28*f+14*x+53)/1500 := by
  unfold lowAff lowPenalty
  unfold lowRootPoly at he
  linear_combination (7*(20*f-7)/7200 + 7/180*(x-f))*he

#print axioms lowAt
#print axioms lowAxis
#print axioms lowRootPoly
#print axioms lowPenalty
#print axioms lowAff
#print axioms low_axis_value
#print axioms low_aff_eq
#print axioms low_mono
#print axioms low_root
#print axioms low_bounds
#print axioms low_tangent

end
end MaisO51
