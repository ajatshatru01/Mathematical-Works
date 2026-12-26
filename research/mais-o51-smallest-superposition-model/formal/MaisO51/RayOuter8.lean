import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win8p0Data : List BoxTerm :=
  [(-9006010000000000000000000000000000000000000000000000, 6, 8, 0),
   (-16210818000000000000000000000000000000000000000000000, 6, 4, 4),
   (-7294868100000000000000000000000000000000000000000000, 6, 0, 8),
   (486324540000000000000000000000000000000000000000000000, 5, 4, 1),
   (-324216360000000000000000000000000000000000000000000000, 5, 4, 0),
   (437692086000000000000000000000000000000000000000000000, 5, 0, 5),
   (-736781678100000000000000000000000000000000000000000000, 5, 0, 4),
   (-2669921724600000000000000000000000000000000000000000000, 5, 0, 3),
   (540360600000000000000000000000000000000000000000000000, 4, 5, 0),
   (-821348112000000000000000000000000000000000000000000000, 4, 4, 0),
   (486324540000000000000000000000000000000000000000000000, 4, 1, 4),
   (-739213300800000000000000000000000000000000000000000000, 4, 0, 4),
   (26808640267500000000000000000000000000000000000000000000, 4, 0, 2),
   (-4595766903000000000000000000000000000000000000000000000, 4, 0, 1),
   (1531922301000000000000000000000000000000000000000000000, 4, 0, 0),
   (-854670349000000000000000000000000000000000000000000000, 3, 4, 0),
   (-14589736200000000000000000000000000000000000000000000000, 3, 1, 1),
   (9726490800000000000000000000000000000000000000000000000, 3, 1, 0),
   (-324216360000000000000000000000000000000000000000000000, 3, 0, 4),
   (-31222035468000000000000000000000000000000000000000000000, 3, 0, 1),
   (-4104579117600000000000000000000000000000000000000000000, 3, 0, 0),
   (-2966579694000000000000000000000000000000000000000000000, 2, 3, 0),
   (28976837175000000000000000000000000000000000000000000000, 2, 2, 0),
   (-34691150520000000000000000000000000000000000000000000000, 2, 1, 0),
   (9726490800000000000000000000000000000000000000000000000, 2, 0, 1),
   (27469936555705976194397650994655673489684392800286380601, 2, 0, 0),
   (-4025686470000000000000000000000000000000000000000000000, 1, 1, 0),
   (-4560643464000000000000000000000000000000000000000000000, 1, 0, 0),
   (1341895490000000000000000000000000000000000000000000000, 0, 0, 0)]

def win8p0 (d h k : ℝ) :=
  boxEval win8p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 50658806250000000000000000000000000000000000000000000000

def win8p0Tree : GridProof :=
  (.sy .pos (.sz (.sx .pos .pos) (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz .pos (.sx .pos (.sz (.sx .pos .pos) .pos)))) (.sx .pos (.sz .pos (.sx (.sy (.sz .pos .pos) .pos) (.sz (.sy (.sx (.sy (.sz .pos (.sy (.sz (.sx .pos .keep) (.sx .pos .keep)) (.sx .pos .keep))) (.sz .pos (.sx .pos .keep))) (.sy (.sz (.sx (.sy (.sx (.sz .pos .keep) (.sz .pos .keep)) (.sx (.sz .pos .keep) (.sz .pos .keep))) (.sy (.sz .pos .keep) (.sz .pos .keep))) .keep) (.sx (.sz .pos .keep) (.sz .pos .keep)))) .pos) (.sy (.sx (.sy (.sx (.sz (.sz (.sy .pos (.sx .pos .keep)) (.sy .pos (.sx .pos .keep))) .pos) (.sx (.sz .keep .pos) (.sy (.sz .keep .pos) (.sz .keep .pos)))) (.sz (.sx (.sz (.sx .pos .keep) (.sx .pos .keep)) .keep) (.sy (.sx .pos .pos) (.sx .pos (.sx .pos .pos))))) (.sy (.sy (.sz .keep .pos) (.sx (.sz .keep .pos) .pos)) (.sx (.sz .keep .pos) (.sy (.sz .keep .pos) (.sz .keep .pos))))) (.sx .pos .pos))))))))))))

theorem win8p0Grid : gridCheck (2^384) win8p0Data ⟨57,64,64⟩ ⟨56,60,64⟩ ⟨57,62,64⟩
    win8p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win8p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win8p0 d h k ∨ rayInside (Icc (57/64:ℝ) (64/64)) (Icc (56/64:ℝ) (60/64)) (Icc (57/64:ℝ) (62/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win8p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 50658806250000000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win8p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (949/1000) (227/250) (9337/10000) (183/1000) = win8p0 d h k := by
  norm_num [win8p0,win8p0Data,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      rayCompare,rayF,shapeA,shapeB,coAt,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

def win8p1Data : List BoxTerm :=
  [(-9006010000000000000000000000000000000000000000000000, 6, 8, 0),
   (-16210818000000000000000000000000000000000000000000000, 6, 4, 4),
   (-7294868100000000000000000000000000000000000000000000, 6, 0, 8),
   (486324540000000000000000000000000000000000000000000000, 5, 4, 1),
   (-324216360000000000000000000000000000000000000000000000, 5, 4, 0),
   (437692086000000000000000000000000000000000000000000000, 5, 0, 5),
   (-751371414300000000000000000000000000000000000000000000, 5, 0, 4),
   (-2757460141800000000000000000000000000000000000000000000, 5, 0, 3),
   (540360600000000000000000000000000000000000000000000000, 4, 5, 0),
   (-821348112000000000000000000000000000000000000000000000, 4, 4, 0),
   (486324540000000000000000000000000000000000000000000000, 4, 1, 4),
   (-739213300800000000000000000000000000000000000000000000, 4, 0, 4),
   (27902870482500000000000000000000000000000000000000000000, 4, 0, 2),
   (-5033458989000000000000000000000000000000000000000000000, 4, 0, 1),
   (1677819663000000000000000000000000000000000000000000000, 4, 0, 0),
   (-870881167000000000000000000000000000000000000000000000, 3, 4, 0),
   (-14589736200000000000000000000000000000000000000000000000, 3, 1, 1),
   (9726490800000000000000000000000000000000000000000000000, 3, 1, 0),
   (-324216360000000000000000000000000000000000000000000000, 3, 0, 4),
   (-32972803812000000000000000000000000000000000000000000000, 3, 0, 1),
   (-3754425448800000000000000000000000000000000000000000000, 3, 0, 0),
   (-3063844602000000000000000000000000000000000000000000000, 2, 3, 0),
   (30192648525000000000000000000000000000000000000000000000, 2, 2, 0),
   (-36636448680000000000000000000000000000000000000000000000, 2, 1, 0),
   (9726490800000000000000000000000000000000000000000000000, 2, 0, 1),
   (28859428020741784272894340811032735669684392800286380601, 2, 0, 0),
   (-4512011010000000000000000000000000000000000000000000000, 1, 1, 0),
   (-4171583832000000000000000000000000000000000000000000000, 1, 0, 0),
   (1504003670000000000000000000000000000000000000000000000, 0, 0, 0)]

def win8p1 (d h k : ℝ) :=
  boxEval win8p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 50658806250000000000000000000000000000000000000000000000

def win8p1Tree : GridProof :=
  (.sy .pos (.sz (.sx .pos .pos) (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz .pos (.sx .pos (.sz (.sx .pos .pos) .pos)))) (.sx .pos (.sz .pos (.sx (.sy (.sz .pos .pos) .pos) (.sz (.sy (.sx (.sy (.sz .pos (.sy (.sz (.sx .pos .keep) (.sx .pos .keep)) (.sx .pos .keep))) (.sz .pos (.sx .pos .keep))) (.sy (.sz (.sx (.sy (.sx (.sz .pos .keep) (.sz .pos .keep)) (.sx (.sz .pos .keep) (.sz .pos .keep))) (.sy (.sz .pos .keep) (.sz .pos .keep))) .keep) (.sx (.sz .pos .keep) (.sz .pos .keep)))) .pos) (.sy (.sx (.sy (.sx (.sz (.sz (.sy .pos (.sx .pos .keep)) (.sy .pos (.sx .pos .keep))) .pos) (.sx (.sz .keep .pos) (.sy (.sz .keep .pos) (.sz .keep .pos)))) (.sz (.sx (.sz (.sx .pos .keep) (.sx .pos .keep)) .keep) (.sy (.sx .pos .pos) (.sx .pos (.sx .pos .pos))))) (.sy (.sy (.sz .keep .pos) (.sx (.sz .keep .pos) .pos)) (.sx (.sz .keep .pos) (.sy (.sz .keep .pos) (.sz .keep .pos))))) (.sx .pos .pos))))))))))))

theorem win8p1Grid : gridCheck (2^384) win8p1Data ⟨57,64,64⟩ ⟨56,60,64⟩ ⟨57,62,64⟩
    win8p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win8p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win8p1 d h k ∨ rayInside (Icc (57/64:ℝ) (64/64)) (Icc (56/64:ℝ) (60/64)) (Icc (57/64:ℝ) (62/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win8p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 50658806250000000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win8p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (949/1000) (227/250) (9337/10000) (189/1000) = win8p1 d h k := by
  norm_num [win8p1,win8p1Data,boxEval,boxPowers,
      show (2 : Fin 9).val = 2 from rfl,
      show (3 : Fin 9).val = 3 from rfl,
      show (4 : Fin 9).val = 4 from rfl,
      show (5 : Fin 9).val = 5 from rfl,
      show (6 : Fin 9).val = 6 from rfl,
      show (7 : Fin 9).val = 7 from rfl,
      show (8 : Fin 9).val = 8 from rfl,
      rayCompare,rayF,shapeA,shapeB,coAt,chartA,chartB,commonA,commonB,affineA,affineB,rowVariance,offset]
  field_simp
  ring

theorem win8_proof {m : ℝ} (hm : m ∈ Icc (183/1000:ℝ) (189/1000)) :
    rayWindow m (Icc (57/64:ℝ) (64/64)) (Icc (56/64:ℝ) (60/64)) (Icc (57/64:ℝ) (62/64)) := by
  apply ray_window_at hm (show rayTrialBox (949/1000) (227/250) (9337/10000) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win8p0_eq hd]
    exact win8p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win8p1_eq hd]
    exact win8p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win8p0Data
#print axioms win8p0
#print axioms win8p0Tree
#print axioms win8p0Grid
#print axioms win8p0Pos1
#print axioms win8p0_eq
#print axioms win8p1Data
#print axioms win8p1
#print axioms win8p1Tree
#print axioms win8p1Grid
#print axioms win8p1Pos1
#print axioms win8p1_eq
#print axioms win8_proof

end
end MaisO51
