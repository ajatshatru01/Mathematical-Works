import MaisO51.Disappearance
import MaisO51.WinnerCount

namespace MaisO51
noncomputable section
open Set

theorem tail_count {S I l c : ℝ} (h : RayDomain S I) (hc : Cut S I c)
    (hl : 0 < l) (he : c < l) :
    (∀ z, Winner ⟨S,I,l⟩ z ↔ axisFamily S I z) ∧
    (winners ⟨S,I,l⟩).ncard = if I = 1 then 4 else 2 := by
  have hp : Admissible ⟨S,I,l⟩ := ⟨h,hl⟩
  have hw := cut_above h hc hl he
  have hr : representatives ⟨S,I,l⟩ = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro z hz
    exact hz.2.1 (axis_family_value hp z ((hw z).mp hz.1)).1
  have hf : (representatives ⟨S,I,l⟩).Finite := hr ▸ finite_empty
  refine ⟨hw,?_⟩
  rw [winner_count hp hf,hr]
  have hm := cut_minimum h hc hl he.le
  unfold AxisCount
  rw [if_pos hm]
  by_cases hi : I = 1 <;> simp [hi]

theorem tiny_cut {c : ℝ} (hc : Cut (3/5) (1/50) c) : c = 0 := by
  have h : RayDomain (3/5) (1/50) := by norm_num [RayDomain]
  apply (cut_zero_iff h hc).mpr
  have hh := participation_floor h.1 h.2.1
  have hs := participation_target _ h.1 h.2.1
  apply le_trans _ (le_csInf hs.1 hh)
  have hx : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [partFloor,qVal,vVal,muVal]
  all_goals linarith

theorem tiny_ray {l : ℝ} (hl : 0 < l) :
    Cut (3/5) (1/50) 0 ∧ MinimumAt ⟨3/5,1/50,l⟩ (7/3750) ∧
    (∀ z, Winner ⟨3/5,1/50,l⟩ z ↔ SameOrbit ⟨1,0,0,muVal (3/5)⟩ z) ∧
    (winners ⟨3/5,1/50,l⟩).ncard = 2 := by
  have h : RayDomain (3/5) (1/50) := by norm_num [RayDomain]
  have hc := cut_sup h
  rw [tiny_cut hc] at hc
  have hm := cut_minimum h hc hl hl.le
  have e : axisValue (3/5) (1/50) = 7/3750 := by norm_num [axisValue,vVal,muVal,qVal]
  rw [e] at hm
  refine ⟨hc,hm,?_⟩
  have hw := tail_count h hc hl hl
  norm_num [axisFamily] at hw
  exact hw

theorem half_axis_tail {l : ℝ} (hl : 5/48 ≤ l) :
    (∀ z, Winner ⟨1/2,1,l⟩ z ↔ axisFamily (1/2) 1 z) ∧
    (winners ⟨1/2,1,l⟩).ncard = 4 := by
  have h : RayDomain (1/2) 1 := by norm_num [RayDomain]
  have hc := cut_sup h
  have hu := strict_cut h hc
  rw [show axisValue (1/2) 1 = 5/48 by norm_num [axisValue,vVal,muVal,qVal]] at hu
  simpa using tail_count h hc (by linarith : 0 < l) (hu.trans_le hl)

theorem tiny_no_event {l : ℝ} (hl : 0 < l) (e : Event) : ¬ Occurs e ⟨3/5,1/50,l⟩ := by
  obtain ⟨hc,_,hw,_⟩ := tiny_ray hl
  have ha (z) (h : Winner ⟨3/5,1/50,l⟩ z) : Axis z := by
    rcases (hw z).mp h with rfl|rfl <;> simp [Axis,flipWeights]
  have hn (z) (h : Representative ⟨3/5,1/50,l⟩ z) : False := h.2.1 (ha z h.1)
  rintro ⟨_,h⟩
  cases e with
  | tie =>
    obtain ⟨x,y,hx,hy,he⟩ := h
    apply he
    rcases (hw x).mp hx with rfl|rfl <;> rcases (hw y).mp hy with rfl|rfl <;>
      simp [SameOrbit,flipWeights]
  | nonaxisTie => obtain ⟨x,_,hx,_⟩ := h; exact hn x hx
  | coexistence => obtain ⟨_,x,hx,h'⟩ := h; exact h' (ha x hx)
  | interfaceHit => obtain ⟨x,_,_,hx,_⟩ := h; exact hn x hx
  | activation => obtain ⟨x,_,_,_,hx,_⟩ := h; exact hn x hx
  | exchange => obtain ⟨x,_,hx,_⟩ := h; exact hn x hx
  | disappearance => exact hl.ne (cut_eq_of_spec hc h)

#print axioms tail_count
#print axioms tiny_cut
#print axioms tiny_ray
#print axioms half_axis_tail
#print axioms tiny_no_event

end
end MaisO51
