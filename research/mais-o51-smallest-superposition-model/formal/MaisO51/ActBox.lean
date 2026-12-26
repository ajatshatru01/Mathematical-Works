import MaisO51.ActIdentity

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096


def actBox (x : CubeSpace 3) := ∀ i, |x i - actCenter i| ≤ actRadius

theorem act_box_iff (x : CubeSpace 3) : actBox x ↔ ∃ y, inCube y ∧ actPoint y = x := by
  have hr : 0 < actRadius := by norm_num [actRadius]
  constructor
  · intro h
    refine ⟨fun i => (x i - actCenter i)/actRadius,?_,?_⟩
    · intro i
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
      exact h i
    · funext i
      unfold actPoint
      rw [mul_div_cancel₀ _ hr.ne']
      ring
  · rintro ⟨y,hy,rfl⟩ i
    unfold actPoint
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (hy i)

theorem act_physical_root : ∃! x, actBox x ∧ actResidual x = 0 := by
  obtain ⟨y,⟨hy,he⟩,hu⟩ := act_root_unique
  refine ⟨actPoint y,⟨(act_box_iff _).mpr ⟨y,hy,rfl⟩,he⟩,?_⟩
  rintro x ⟨hb,hx⟩
  obtain ⟨z,hz,rfl⟩ := (act_box_iff x).mp hb
  exact congrArg actPoint (hu z ⟨hz,hx⟩)

theorem act_limits {x : CubeSpace 3} (hb : actBox x) :
    x 0 ∈ Ioo (4814/10000:ℝ) (4815/10000) ∧
    x 1 ∈ Ioo (6183/10000:ℝ) (6184/10000) ∧
    x 2 ∈ Ioo (20732498/10000000000:ℝ) (20732500/10000000000) := by
  have a := abs_le.mp (hb 0)
  have b := abs_le.mp (hb 1)
  have c := abs_le.mp (hb 2)
  norm_num [actCenter,actRadius,act_last] at a b c
  simp only [mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

#print axioms actBox
#print axioms act_box_iff
#print axioms act_physical_root
#print axioms act_limits

end
end MaisO51
