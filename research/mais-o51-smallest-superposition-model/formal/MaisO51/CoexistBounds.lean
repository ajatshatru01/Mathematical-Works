import MaisO51.CaseIntegration

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def coLo : ℝ := 6727982210321081524837/250000000000000000000000
def coHi : ℝ := 26911928841284326099349/1000000000000000000000000

theorem coLo_lt {c : ℝ} (hc : Cut (3/5) (9/10) c) : coLo < c := by
  have hp : Admissible ⟨3/5,9/10,coLo⟩ := by norm_num [Admissible,RayDomain,coLo]
  apply (hc.2 _ hp.2).mp
  refine ⟨hp.2,trial_compare _ _ hp (1282706702521435/1000000000000000) (1571914529782978/1000000000000000) (860489612982292/1000000000000000) (753978376670558/1000000000000000) .common ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [coLo,closedChamber,closedSide,weakCode,chartA,
    chartB,commonA,commonB,affineA,affineB,offset,rowVariance,axisValue,vVal,muVal,qVal]

theorem cut_orbit_counts {S I c l : ℝ} (h : RayDomain S I) (hc : Cut S I c)
    (hi : I ≠ 1) (hl : 0 < l) (ho : Coexistence ⟨S,I,c⟩) :
    (l ≤ c → 0 < (representatives ⟨S,I,l⟩).ncard) ∧
    (winners ⟨S,I,l⟩).ncard =
      if l < c then 2*(representatives ⟨S,I,l⟩).ncard
      else if l = c then 2*((representatives ⟨S,I,l⟩).ncard+1) else 2 := by
  have hp : Admissible ⟨S,I,l⟩ := ⟨h,hl⟩
  constructor
  · intro he
    apply (ncard_pos (winning_finiteness hp).1).mpr
    have e : ∃ z, Winner ⟨S,I,l⟩ z ∧ ¬ Axis z := by
      rcases he.eq_or_lt with rfl|ht
      · exact ho.2
      obtain ⟨z,hz⟩ := winner_exists hp
      exact ⟨z,hz,fun ha => (cut_super h hc hl).mpr ht ⟨z,hz,ha⟩⟩
    obtain ⟨z,hz,hn⟩ := e
    obtain ⟨x,⟨hx,_⟩,_⟩ := unique_representative hz hn
    exact ⟨x,hx⟩
  · rcases lt_trichotomy l c with ht|rfl|ht
    · have hn : ¬ MinimumAt ⟨S,I,l⟩ (axisValue S I) := by
        rintro ⟨z,hz,hv⟩
        obtain ⟨_,y,hy⟩ := (hc.2 _ hl).mpr ht
        exact not_lt.mpr (hv.symm.le.trans (hz y)) hy
      rw [physical_count hp,AxisCount,if_neg hn,if_pos ht,add_zero]
    · have hm := cut_minimum h hc hl le_rfl
      rw [physical_count hp,AxisCount,if_pos hm]
      simp [hi]
    · rw [if_neg (not_lt.mpr ht.le),if_neg ht.ne']
      simpa [hi] using (tail_count h hc hl ht).2

theorem coexist_counts {c : ℝ} (hc : Cut (3/5) (9/10) c) :
    coLo < c ∧ 4 ≤ (winners ⟨3/5,9/10,c⟩).ncard ∧
    4 ≤ (winners ⟨3/5,10/9,c*10/9⟩).ncard ∧
    ∀ l : ℝ, c < l → (winners ⟨3/5,9/10,l⟩).ncard = 2 ∧
      (winners ⟨3/5,10/9,l*10/9⟩).ncard = 2 := by
  obtain ⟨hp,ho,hd,_⟩ := coexist_pair hc
  have h : RayDomain (3/5) (9/10) := by norm_num [RayDomain]
  have h' : RayDomain (3/5) (10/9) := by norm_num [RayDomain]
  have hl : 0 < c := by linarith
  obtain ⟨hn,he⟩ := cut_orbit_counts h hc (by norm_num) hl ho
  have hn' := hn le_rfl
  simp only [lt_self_iff_false,if_false,if_true] at he
  have e : 4 ≤ (winners ⟨3/5,9/10,c⟩).ncard := by omega
  refine ⟨coLo_lt hc,e,?_,?_⟩
  · have hv := reciprocal_count (p:=⟨3/5,9/10,c⟩) ⟨h,hl⟩
    rw [show dual ⟨3/5,9/10,c⟩ = ⟨3/5,10/9,c*10/9⟩ by norm_num [dual]; ring] at hv
    rwa [← hv]
  · intro l ht
    constructor
    · simpa [show (9/10:ℝ) ≠ 1 by norm_num] using (tail_count h hc (hl.trans ht) ht).2
    · simpa [show (10/9:ℝ) ≠ 1 by norm_num] using (tail_count h' hd (l:=l*10/9) (by linarith) (by linarith)).2

#print axioms coLo
#print axioms coHi
#print axioms coLo_lt
#print axioms cut_orbit_counts
#print axioms coexist_counts

end
end MaisO51
