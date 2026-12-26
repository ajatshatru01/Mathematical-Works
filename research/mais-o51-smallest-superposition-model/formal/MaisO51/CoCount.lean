import MaisO51.CoLocate
import MaisO51.CoUpper

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_unique {c : ℝ} (hc : Cut (3/5) (9/10) c) :
    (representatives (coAt c)).Subsingleton := by
  have h : RayDomain (3/5) (9/10) := by norm_num [RayDomain]
  have hl := (co_enclosure hc).1.1
  have hp : 0 < c := lt_trans (by norm_num [coLo]) hl
  have had : Admissible (coAt c) := ⟨h,hp⟩
  have hm : MinimumAt (coAt c) (21/250) := by
    have e : axisValue (3/5) (9/10) = 21/250 := by norm_num [axisValue,muVal,qVal,vVal]
    rw [← e]
    exact cut_minimum h hc hp le_rfl
  intro x hx y hy
  obtain ⟨d,h₁,k,T,bx,ex,fx,gx⟩ := co_locate hl had hm hx
  obtain ⟨a,b,r,U,by',ey,fy,gy⟩ := co_locate hl had hm hy
  obtain ⟨rfl,rfl,rfl⟩ := co_midpoint hl bx by' (co_nonnegative had hm) fx fy
  have hC : 0 < shapeC (coAt c) (21/250) := by norm_num [shapeC,coAt,qVal]
  have e : T = U := mul_left_cancel₀ (by positivity : 2*shapeC (coAt c) (21/250) ≠ 0) (gx.trans gy.symm)
  subst U
  exact ex.symm.trans ey

theorem co_cut_count {c : ℝ} (hc : Cut (3/5) (9/10) c) :
    (representatives (coAt c)).ncard = 1 ∧ (winners (coAt c)).ncard = 4 ∧
    (winners ⟨3/5,10/9,c*10/9⟩).ncard = 4 := by
  have h : RayDomain (3/5) (9/10) := by norm_num [RayDomain]
  obtain ⟨he,ho,_⟩ := coexist_pair hc
  have hp : 0 < c := by linarith
  have had : Admissible (coAt c) := ⟨h,hp⟩
  have hu : (representatives (coAt c)).ncard ≤ 1 :=
    (ncard_le_one_iff (winning_finiteness had).1).mpr (fun hx hy => co_unique hc hx hy)
  obtain ⟨hn,hv⟩ := cut_orbit_counts h hc (by norm_num) hp ho
  have e := hn le_rfl
  simp only [lt_self_iff_false,if_false,if_true] at hv
  have hv' := reciprocal_count had
  rw [show dual (coAt c) = ⟨3/5,10/9,c*10/9⟩ by norm_num [dual,coAt]; ring] at hv'
  rw [← hv']
  unfold coAt at hu ⊢
  omega

#print axioms co_unique
#print axioms co_cut_count

end
end MaisO51
