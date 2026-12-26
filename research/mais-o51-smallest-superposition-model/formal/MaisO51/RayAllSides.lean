import MaisO51.RaySideBase
import MaisO51.RaySide0
import MaisO51.RaySide1
import MaisO51.RaySide2
import MaisO51.RaySide3
import MaisO51.RaySide4
import MaisO51.RaySide5
import MaisO51.RaySide6
import MaisO51.RaySide7
import MaisO51.RaySide8
import MaisO51.RaySide9

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem ray_side0 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (127/750:ℝ) (171/1000)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (503/625) (538/625) (4773/5000) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel0FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel0RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel0RK_pos hd hd' hh hk hu

theorem ray_side1 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (171/1000:ℝ) (7/40)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (2151/2500) (8663/10000) (9329/10000) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel1FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel1RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel1RK_pos hd hd' hh hk hu

theorem ray_side2 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (7/40:ℝ) (9/50)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (567/625) (8799/10000) (578/625) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel2FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel2RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel2RK_pos hd hd' hh hk hu

theorem ray_side3 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (9/50:ℝ) (37/200)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (4679/5000) (4483/5000) (2321/2500) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel3FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel3RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel3RK_pos hd hd' hh hk hu

theorem ray_side4 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (37/200:ℝ) (19/100)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (596/625) (9127/10000) (9363/10000) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel4FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel4RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel4RK_pos hd hd' hh hk hu

theorem ray_side5 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (19/100:ℝ) (97/500)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (603/625) (579/625) (9447/10000) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel5FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel5RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel5RK_pos hd hd' hh hk hu

theorem ray_side6 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (97/500:ℝ) (99/500)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (9723/10000) (9377/10000) (2381/2500) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel6FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel6RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel6RK_pos hd hd' hh hk hu

theorem ray_side7 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (99/500:ℝ) (201/1000)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (611/625) (9471/10000) (9591/10000) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel7FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel7RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel7RK_pos hd hd' hh hk hu

theorem ray_side8 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (201/1000:ℝ) (407/2000)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (2453/2500) (9541/10000) (9643/10000) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel8FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel8RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel8RK_pos hd hd' hh hk hu

theorem ray_side9 {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m)
    (hu : rayC m ∈ Icc (407/2000:ℝ) (411/2000)) : raySides l m := by
  apply ray_sides_of_compare hp hm (show rayTrialBox (4919/5000) (1919/2000) (2421/2500) by norm_num [rayTrialBox])
  · exact fun hd hd' hh hk => panel9FM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel9RM_pos hd hd' hh hk hu
  · exact fun hd hd' hh hk => panel9RK_pos hd hd' hh hk hu

theorem ray_all_sides {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) :
    raySides l m := by
  obtain ⟨_,ha,hb⟩ := ray_range hp hm
  by_cases h0 : rayC m ≤ 171/1000
  · exact ray_side0 hp hm ⟨by linarith,h0⟩
  by_cases h1 : rayC m ≤ 7/40
  · exact ray_side1 hp hm ⟨by linarith,h1⟩
  by_cases h2 : rayC m ≤ 9/50
  · exact ray_side2 hp hm ⟨by linarith,h2⟩
  by_cases h3 : rayC m ≤ 37/200
  · exact ray_side3 hp hm ⟨by linarith,h3⟩
  by_cases h4 : rayC m ≤ 19/100
  · exact ray_side4 hp hm ⟨by linarith,h4⟩
  by_cases h5 : rayC m ≤ 97/500
  · exact ray_side5 hp hm ⟨by linarith,h5⟩
  by_cases h6 : rayC m ≤ 99/500
  · exact ray_side6 hp hm ⟨by linarith,h6⟩
  by_cases h7 : rayC m ≤ 201/1000
  · exact ray_side7 hp hm ⟨by linarith,h7⟩
  by_cases h8 : rayC m ≤ 407/2000
  · exact ray_side8 hp hm ⟨by linarith,h8⟩
  exact ray_side9 hp hm ⟨by linarith,by linarith⟩

#print axioms ray_side0
#print axioms ray_side1
#print axioms ray_side2
#print axioms ray_side3
#print axioms ray_side4
#print axioms ray_side5
#print axioms ray_side6
#print axioms ray_side7
#print axioms ray_side8
#print axioms ray_side9
#print axioms ray_all_sides

end
end MaisO51
