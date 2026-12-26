import MaisO51.Systems

/-! The corrected lower-region barrier and the affine branch. -/
namespace MaisO51
noncomputable section
variable {S a t b : ℝ}

theorem positive_branch (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    {c : CornerCode} (h : closedChamber c a t b) :
    scalarLoss S a t b = chamberLoss S c (a,t,b) :=
  (chamber_match (x := (a,t,b)) h0 h1 ha.ne' ht.ne' h).1.symm

set_option maxHeartbeats 1200000 in
theorem t38_corner (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : b + a ≤ 0) (hc : b + t ≤ 0) (hz : 0 ≤ b + a + t) :
    let x := -(b+a)
    let y := -(b+t)
    let z := b+a+t
    12*a^2*t*(scalarLoss S a t b - vVal S) =
      qVal S^2 * (3*x*a^2 + 3*y^2*z + y*z^2*((z-2)^2+2) + z^3*((z-3/2)^2+3/4)) := by
  have h : closedChamber ⟨false,false,false,true⟩ a t b :=
    ⟨show b ≤ 0 by linarith,hb,hc,hz⟩
  rw [positive_branch h0 h1 ha ht h]
  norm_num [chamberLoss,lossFormula,momentFormula,momentSlope,branchTable,codeAt,branchPower,
    vVal,muVal]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem t38_edge (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : b+a ≤ 0) (hu : 0 ≤ b+t) :
    let u := b+t
    let q := qVal S
    12*t*(scalarLoss S a t b - vVal S) =
      q * (3*q*(-(b+a)) + u*(4*(u-3*q/4)^2+3*q*(1-3*q/4)) +
        q*a*((a+2*u-3/2)^2+2*(u-1/2)^2+1/4)) := by
  have h : closedChamber ⟨false,false,true,true⟩ a t b :=
    ⟨show b ≤ 0 by linarith,hb,hu,show 0 ≤ b+a+t by linarith⟩
  rw [positive_branch h0 h1 ha ht h]
  norm_num [chamberLoss,lossFormula,momentFormula,momentSlope,branchTable,codeAt,branchPower,
    vVal,muVal,qVal]
  field_simp
  ring

theorem positive_barrier (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : b ≤ -a) : vVal S < scalarLoss S a t b := by
  have hq : 0 < qVal S := sub_pos.mpr h1
  have hba : b+a ≤ 0 := by linarith
  have hx : 0 ≤ -(b+a) := neg_nonneg.mpr hba
  rcases le_or_gt 0 (b+t) with hu | hu
  · have hk : 0 < 1-3*qVal S/4 := by unfold qVal; linarith
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (show 0 ≤ 12*t by positivity)
    rw [t38_edge h0 h1 ha ht hba hu]
    positivity
  · rcases le_or_gt (b+a+t) 0 with hz | hz
    · have h : closedChamber ⟨false,false,false,false⟩ a t b :=
        ⟨show b ≤ 0 by linarith,hba,hu.le,hz⟩
      rw [positive_branch h0 h1 ha ht h]
      norm_num [chamberLoss,lossFormula,momentFormula,momentSlope,branchTable,codeAt,branchPower,
        vVal,muVal]
      nlinarith [sq_pos_of_pos hq]
    · have hy := neg_pos.mpr hu
      apply sub_pos.mp
      apply pos_of_mul_pos_right _ (show 0 ≤ 12*a^2*t by positivity)
      rw [t38_corner h0 h1 ha ht hba hu.le hz.le]
      positivity

set_option maxHeartbeats 1500000 in
theorem positive_affine (h0 : 0 < S) (h1 : S < 1) (ha : 0 < a) (ht : 0 < t)
    (hb : 0 ≤ b) :
    scalarLoss S a t b = ((1-a)^2+t^2)*vVal S + (b+(a+t-1)*muVal S)^2 := by
  have h : closedChamber ⟨true,true,true,true⟩ a t b :=
    ⟨hb,show 0 ≤ b+a by positivity,show 0 ≤ b+t by positivity,show 0 ≤ b+a+t by positivity⟩
  rw [positive_branch h0 h1 ha ht h]
  norm_num [chamberLoss,lossFormula,momentFormula,momentSlope,branchTable,codeAt,branchPower,
    vVal,muVal,qVal]
  field_simp
  ring

#print axioms positive_branch
#print axioms t38_corner
#print axioms t38_edge
#print axioms positive_barrier
#print axioms positive_affine

end
end MaisO51
