import MaisO51.RayAllSides
import MaisO51.RayUnique0
import MaisO51.RayPositive1
import MaisO51.RayPositive2
import MaisO51.RayPositive3
import MaisO51.RayPositive4
import MaisO51.RayPositive5
import MaisO51.RayPositive6
import MaisO51.RayPositive7
import MaisO51.RayPositive8
import MaisO51.RayPositive9
import MaisO51.RayPositive10

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem ray_window_all {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) :
    rayUniqueAt (rayC m) := by
  obtain ⟨_,ha,hb⟩ := ray_range hp hm
  by_cases h0 : rayC m ≤ 17/100
  · exact ray_unique0 ⟨by linarith,h0⟩
  by_cases h1 : rayC m ≤ 1707/10000
  · exact ray_unique1 ⟨by linarith,h1⟩
  by_cases h2 : rayC m ≤ 343/2000
  · exact ray_unique2 ⟨by linarith,h2⟩
  by_cases h3 : rayC m ≤ 69/400
  · exact ray_unique3 ⟨by linarith,h3⟩
  by_cases h4 : rayC m ≤ 87/500
  · exact ray_unique4 ⟨by linarith,h4⟩
  by_cases h5 : rayC m ≤ 22/125
  · exact ray_unique5 ⟨by linarith,h5⟩
  by_cases h6 : rayC m ≤ 179/1000
  · exact ray_unique6 ⟨by linarith,h6⟩
  by_cases h7 : rayC m ≤ 183/1000
  · exact ray_unique7 ⟨by linarith,h7⟩
  by_cases h8 : rayC m ≤ 189/1000
  · exact ray_unique8 ⟨by linarith,h8⟩
  by_cases h9 : rayC m ≤ 99/500
  · exact ray_unique9 ⟨by linarith,h9⟩
  exact ray_unique10 ⟨by linarith,by linarith⟩

theorem ray_subsingleton {l : ℝ} (hl : 0 < l) : (representatives (coAt l)).Subsingleton := by
  have hp : Admissible (coAt l) := ⟨by norm_num [coAt,RayDomain],hl⟩
  obtain ⟨z,hz⟩ := winner_exists hp
  have hm : MinimumAt (coAt l) (loss (coAt l) z) := ⟨z,hz,rfl⟩
  exact ray_unique_at hp hm (ray_all_sides hp hm) (ray_window_all hp hm)

theorem ray_count_all {c l : ℝ} (hc : Cut (3/5) (9/10) c) (hl : 0 < l) :
    (winners (coAt l)).ncard = (if l = c then 4 else 2) ∧
    (winners ⟨3/5,10/9,l*10/9⟩).ncard = (if l = c then 4 else 2) := by
  have hp : Admissible (coAt l) := ⟨by norm_num [coAt,RayDomain],hl⟩
  have he := reciprocal_count hp
  rw [show dual (coAt l) = ⟨3/5,10/9,l*10/9⟩ by norm_num [dual,coAt]; ring] at he
  rw [← he,and_self]
  rcases lt_trichotomy l c with ht|rfl|ht
  · have hu : (representatives (coAt l)).ncard ≤ 1 :=
      (ncard_le_one_iff (winning_finiteness hp).1).mpr (fun hx hy => ray_subsingleton hl hx hy)
    obtain ⟨hn,hv⟩ := cut_orbit_counts (show RayDomain (3/5) (9/10) by norm_num [RayDomain]) hc (by norm_num) hl (coexist_pair hc).2.1
    have e := hn ht.le
    rw [if_pos ht] at hv
    rw [if_neg ht.ne]
    unfold coAt at hu ⊢
    omega
  · rw [if_pos rfl]
    exact (co_cut_count hc).2.1
  · rw [if_neg ht.ne']
    exact ((coexist_counts hc).2.2.2 _ ht).1

theorem ray_count_dual {c l : ℝ} (hc : Cut (3/5) (9/10) c) (hl : 0 < l) :
    (winners ⟨3/5,10/9,l⟩).ncard = if l = c*10/9 then 4 else 2 := by
  have h := (ray_count_all hc (l:=l*9/10) (by positivity)).2
  rw [show l*9/10*10/9 = l by ring] at h
  rw [h]
  by_cases ht : l = c*10/9
  · rw [if_pos ht,if_pos (show l*9/10 = c by linarith)]
  · rw [if_neg ht,if_neg (show l*9/10 ≠ c by intro h'; apply ht; linarith)]

#print axioms ray_window_all
#print axioms ray_subsingleton
#print axioms ray_count_all
#print axioms ray_count_dual

end
end MaisO51
