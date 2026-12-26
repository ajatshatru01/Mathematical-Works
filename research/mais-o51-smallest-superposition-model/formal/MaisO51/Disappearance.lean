import MaisO51.Participation
import MaisO51.AxisLimit

namespace MaisO51
noncomputable section
variable {S I c : ℝ}

theorem strict_cut_normal (h : RayDomain S I) (hc : Cut S I c) (hi : I ≤ 1) :
    c < axisValue S I := by
  have hv := (vVal_bounds h.1 h.2.1).1
  have hq : 0 < qVal S := sub_pos.mpr h.2.1
  have hi' := h.2.2
  rcases hc.1.eq_or_lt with he|hp
  · rw [← he,axisValue,min_eq_right hi]
    exact mul_pos hi' hv
  by_cases hn : Coexistence ⟨S,I,c⟩
  · obtain ⟨z,hw,hz⟩ := hn.2
    exact ((cut_tie h hc hp le_rfl hz).mp hw).symm.trans_lt (gain_bound h hz)
  rw [axisValue,min_eq_right hi]
  exact (limiting_axis h hc hp hn hi).trans_lt (by nlinarith)

theorem strict_cut (h : RayDomain S I) (hc : Cut S I c) : c < axisValue S I := by
  rcases le_total I 1 with hi|hi
  · exact strict_cut_normal h hc hi
  have u := strict_cut_normal ⟨h.1,h.2.1,one_div_pos.mpr h.2.2⟩ (cut_swap h hc)
    ((div_le_iff₀ h.2.2).mpr (by simpa))
  rw [axis_swap h.2.2,mul_comm]
  exact (div_lt_iff₀ h.2.2).mp u

theorem at_cut (h : RayDomain S I) (hc : Cut S I c) (hp : 0 < c) : AtCut S I c :=
  ⟨cut_minimum h hc hp le_rfl,fun _ hz => cut_tie h hc hp le_rfl hz,
    fun _ hw _ _ _ hl _ hy => cross_mono hw hl hy,
    fun hn => ⟨limiting_axis h hc hp hn,cut_distance h hc hp hn⟩⟩

theorem cut_spec (h : RayDomain S I) (hc : Cut S I c) : CutSpec S I c :=
  ⟨hc,strict_cut h hc,cut_swap h hc,gains_nonempty S I,gains_bdd h,
    cut_eq_of_spec hc (cut_sup h),at_cut h hc,
    fun _ hl => ⟨cut_super h hc hl,cut_minimum h hc hl,cut_above h hc hl⟩⟩

theorem disappearance_target : DisappearanceTarget :=
  ⟨participation_target,fun _ _ h =>
    ⟨⟨_,cut_sup h,fun _ hc => cut_eq_of_spec hc (cut_sup h)⟩,fun _ hc => cut_spec h hc⟩⟩

theorem cut_coexistence (h : RayDomain S I) (hc : Cut S I c) (hp : 0 < c) :
    Coexistence ⟨S,I,c⟩ ↔ c ∈ quotientSet S I := by
  constructor
  · rintro ⟨_,z,hw,hz⟩
    exact ⟨z,hz,((cut_tie h hc hp le_rfl hz).mp hw).symm⟩
  · rintro ⟨z,hz,he⟩
    obtain ⟨a,ha⟩ := axis_family_exists S I
    obtain ⟨hu,hv⟩ := axis_family_value (p := ⟨S,I,c⟩) ⟨h,hp⟩ a ha
    exact ⟨⟨a,(winner_at_value (cut_minimum h hc hp le_rfl)).mpr hv,hu⟩,
      ⟨z,(cut_tie h hc hp le_rfl hz).mpr he.symm,hz⟩⟩

theorem forced_coexistence (h : RayDomain S I) (hc : Cut S I c) (hp : 0 < c)
    (hi : I ≤ 1) (ht : (I-qVal S)*vVal S/2 < c) : Coexistence ⟨S,I,c⟩ := by
  by_contra hn
  exact (not_le.mpr ht) (limiting_axis h hc hp hn hi)

theorem cut_zero_iff (h : RayDomain S I) (hc : Cut S I c) :
    c = 0 ↔ min I (1/I) ≤ sInf (participationSet S) := by
  have e := (participation_target S h.1 h.2.1).2.2.2.2.2.1 I c h.2.2 hc
  rw [← not_lt,← e,not_lt]
  exact ⟨fun u => u.le, fun u => le_antisymm u hc.1⟩

#print axioms strict_cut_normal
#print axioms strict_cut
#print axioms at_cut
#print axioms cut_spec
#print axioms disappearance_target
#print axioms cut_coexistence
#print axioms forced_coexistence
#print axioms cut_zero_iff

end
end MaisO51
