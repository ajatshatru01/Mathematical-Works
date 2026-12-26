import MaisO51.CutBase
namespace MaisO51
noncomputable section
open Set MeasureTheory Filter Topology
variable {S I l c : ℝ}


set_option maxHeartbeats 1000000 in
theorem cut_near (h : RayDomain S I) (hc : Cut S I c) (hp : 0 < c)
    (hn : ¬ Coexistence ⟨S,I,c⟩) (P : ℝ → Config → Prop)
    (ho : ∀ a, axisFamily S I a → ∀ᶠ x : ℝ × Physical in 𝓝 (c,coords a), P x.1 (unpack x.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → c-δ < l → l < c →
      ∀ z, Winner ⟨S,I,l⟩ z → P l z := by
  by_contra! bad
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictMono_tendsto c
  have hh : 0 < c/2 := half_pos hp
  choose l hl hv he z hw hb using fun n =>
    bad (c - max (c/2) (u n)) (sub_pos.mpr (max_lt (by linarith) (hu n)))
  simp only [sub_sub_cancel,max_lt_iff] at hv
  have tl : Tendsto l atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (hv n).2.le) (fun n => (he n).le)
  have hu' (n) : loss ⟨S,I,l n⟩ (z n) ≤ axisValue S I :=
    winner_sublevel ⟨h,hl n⟩ (hw n)
  have hs (n) : coords (z n) ∈ axisSublevel ⟨S,I,c/2⟩ := by
    refine ⟨z n,le_trans ?_ (hu' n),rfl⟩
    rw [loss_penalty,loss_penalty ⟨S,I,l n⟩]
    dsimp
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hv n).1.le zero_le_two) (sq_nonneg _))
  obtain ⟨a,_,φ,hφ,ta⟩ := (sublevel_compact (p := ⟨S,I,c/2⟩) ⟨h,hh⟩).tendsto_subseq hs
  let F (x : ℝ × Physical) := physicalLoss ⟨S,I,c⟩ x.2 +
    2*(x.1-c)*(x.2.1*x.2.2.1)^2
  have hf : Continuous F := by
    exact ((loss_continuous (p := ⟨S,I,c⟩) ⟨h,hp⟩).comp continuous_snd).add (by fun_prop)
  have te : Tendsto (fun n => (l (φ n),coords (z (φ n)))) atTop (𝓝 (c,a)) :=
    (tl.comp hφ.tendsto_atTop).prodMk_nhds ta
  have hloss : F (c,a) ≤ axisValue S I := by
    apply le_of_tendsto (hf.continuousAt.tendsto.comp te)
    apply Eventually.of_forall
    intro n
    apply le_trans _ (hu' (φ n))
    apply le_of_eq
    change loss ⟨S,I,c⟩ (z (φ n)) + 2*(l (φ n)-c)*_ = _
    rw [loss_penalty,loss_penalty ⟨S,I,l (φ n)⟩]
    simp only [coords]
    ring
  have ha : loss ⟨S,I,c⟩ (unpack a) ≤ axisValue S I := by simpa [F,physicalLoss] using hloss
  obtain ⟨b,hb'⟩ := axis_family_exists S I
  obtain ⟨hax,heq⟩ := axis_family_value (p := ⟨S,I,c⟩) ⟨h,hp⟩ b hb'
  have hm := cut_minimum h hc hp le_rfl
  have wb := (winner_at_value hm).mpr heq
  have eq := le_antisymm ha (heq.ge.trans (wb _))
  have ax : Axis (unpack a) := by
    apply Classical.byContradiction
    intro hx
    exact hn ⟨⟨b,wb,hax⟩,unpack a,(winner_at_value hm).mpr eq,hx⟩
  have hh' := ho (unpack a) ((axis_family_exact (p := ⟨S,I,c⟩) ⟨h,hp⟩ _).mpr ⟨ax,eq⟩)
  obtain ⟨n,hn'⟩ := (te.eventually hh').exists
  exact hb (φ n) hn'

set_option maxHeartbeats 1000000 in
theorem cut_distance (h : RayDomain S I) (hc : Cut S I c) (hp : 0 < c)
    (hn : ¬ Coexistence ⟨S,I,c⟩) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → c-δ < l → l < c → ∀ z, Winner ⟨S,I,l⟩ z →
      ∃ a, axisFamily S I a ∧ configDistSq z a < ε^2 := by
  apply cut_near h hc hp hn (fun _ z => ∃ a, axisFamily S I a ∧ configDistSq z a < ε^2)
  intro a ha
  have ht : Continuous (fun x : ℝ × Physical => configDistSq (unpack x.2) a) := by
    unfold configDistSq unpack
    fun_prop
  have e : configDistSq (unpack (coords a)) a < ε^2 := by
    simpa [configDistSq,unpack,coords] using sq_pos_of_pos hε
  have hh : ∀ᶠ x : ℝ × Physical in 𝓝 (c,coords a), configDistSq (unpack x.2) a < ε^2 :=
    (ht.tendsto (c,coords a)).eventually (gt_mem_nhds e)
  filter_upwards [hh] with x hx
  exact ⟨a,ha,hx⟩

#print axioms cut_near
#print axioms cut_distance

end
end MaisO51
