import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win0p0Data : List BoxTerm :=
  [(-1454567909240722656250000000000000000000000000000, 6, 8, 0),
   (-2618222236633300781250000000000000000000000000000, 6, 4, 4),
   (-1178200006484985351562500000000000000000000000000, 6, 0, 8),
   (78546667098999023437500000000000000000000000000000, 5, 4, 1),
   (-52364444732666015625000000000000000000000000000000, 5, 4, 0),
   (70692000389099121093750000000000000000000000000000, 5, 0, 5),
   (-113630845069885253906250000000000000000000000000000, 5, 0, 4),
   (-399017068862915039062500000000000000000000000000000, 5, 0, 3),
   (87274074554443359375000000000000000000000000000000, 4, 5, 0),
   (-132656593322753906250000000000000000000000000000000, 4, 4, 0),
   (78546667098999023437500000000000000000000000000000, 4, 1, 4),
   (-119390933990478515625000000000000000000000000000000, 4, 0, 4),
   (3927333354949951171875000000000000000000000000000000, 4, 0, 2),
   (-581245336532592773437500000000000000000000000000000, 4, 0, 1),
   (193748445510864257812500000000000000000000000000000, 4, 0, 0),
   (-132074766159057617187500000000000000000000000000000, 3, 4, 0),
   (-2356400012969970703125000000000000000000000000000000, 3, 1, 1),
   (1570933341979980468750000000000000000000000000000000, 3, 1, 0),
   (-52364444732666015625000000000000000000000000000000, 3, 0, 4),
   (-4398613357543945312500000000000000000000000000000000, 3, 0, 1),
   (-791750404357910156250000000000000000000000000000000, 3, 0, 0),
   (-443352298736572265625000000000000000000000000000000, 2, 3, 0),
   (4232792615890502929687500000000000000000000000000000, 2, 2, 0),
   (-4887348175048828125000000000000000000000000000000000, 2, 1, 0),
   (1570933341979980468750000000000000000000000000000000, 2, 0, 1),
   (3948112294865190024678347785876245380126074761077801, 2, 0, 0),
   (-471280002593994140625000000000000000000000000000000, 1, 1, 0),
   (-879722671508789062500000000000000000000000000000000, 1, 0, 0),
   (157093334197998046875000000000000000000000000000000, 0, 0, 0)]

def win0p0 (d h k : ℝ) :=
  boxEval win0p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 8181944489479064941406250000000000000000000000000000

def win0p0Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy (.sz .pos (.sy .pos (.sz .pos (.sy .pos (.sy .pos .pos))))) (.sz .pos .pos)) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos (.sy (.sx .pos .pos) .pos)))) (.sx (.sy .pos (.sy .pos (.sz .keep (.sx (.sy (.sx (.sz .keep .pos) (.sz .keep .pos)) (.sx (.sz .keep .pos) (.sz .keep .pos))) (.sy (.sz .keep .pos) (.sx (.sz .keep .pos) .pos)))))) (.sy .pos (.sy .pos (.sy (.sz (.sz (.sx (.sx .keep .pos) .pos) .pos) .pos) (.sz (.sz (.sx (.sx .keep .pos) .pos) .pos) .pos)))))) (.sy .pos (.sz .pos .pos)))) (.sz .pos (.sx (.sz .pos (.sx (.sz .pos .pos) .pos)) .pos)))))))))

theorem win0p0Grid : gridCheck (2^384) win0p0Data ⟨48,53,64⟩ ⟨54,56,64⟩ ⟨60,63,64⟩
    win0p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win0p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win0p0 d h k ∨ rayInside (Icc (48/64:ℝ) (53/64)) (Icc (54/64:ℝ) (56/64)) (Icc (60/64:ℝ) (63/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win0p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 8181944489479064941406250000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win0p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (494/625) (1721/2000) (601/625) (127/750) = win0p0 d h k := by
  norm_num [win0p0,win0p0Data,boxEval,boxPowers,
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

def win0p1Data : List BoxTerm :=
  [(-1454567909240722656250000000000000000000000000000, 6, 8, 0),
   (-2618222236633300781250000000000000000000000000000, 6, 4, 4),
   (-1178200006484985351562500000000000000000000000000, 6, 0, 8),
   (78546667098999023437500000000000000000000000000000, 5, 4, 1),
   (-52364444732666015625000000000000000000000000000000, 5, 4, 0),
   (70692000389099121093750000000000000000000000000000, 5, 0, 5),
   (-113892667293548583984375000000000000000000000000000, 5, 0, 4),
   (-400588002204895019531250000000000000000000000000000, 5, 0, 3),
   (87274074554443359375000000000000000000000000000000, 4, 5, 0),
   (-132656593322753906250000000000000000000000000000000, 4, 4, 0),
   (78546667098999023437500000000000000000000000000000, 4, 1, 4),
   (-119390933990478515625000000000000000000000000000000, 4, 0, 4),
   (3946970021724700927734375000000000000000000000000000, 4, 0, 2),
   (-589100003242492675781250000000000000000000000000000, 4, 0, 1),
   (196366667747497558593750000000000000000000000000000, 4, 0, 0),
   (-132365679740905761718750000000000000000000000000000, 3, 4, 0),
   (-2356400012969970703125000000000000000000000000000000, 3, 1, 1),
   (1570933341979980468750000000000000000000000000000000, 3, 1, 0),
   (-52364444732666015625000000000000000000000000000000, 3, 0, 4),
   (-4430032024383544921875000000000000000000000000000000, 3, 0, 1),
   (-785466670989990234375000000000000000000000000000000, 3, 0, 0),
   (-445097780227661132812500000000000000000000000000000, 2, 3, 0),
   (4254611134529113769531250000000000000000000000000000, 2, 2, 0),
   (-4922257804870605468750000000000000000000000000000000, 2, 1, 0),
   (1570933341979980468750000000000000000000000000000000, 2, 0, 1),
   (3970698613027262657302852239144847723876074761077801, 2, 0, 0),
   (-480007410049438476562500000000000000000000000000000, 1, 1, 0),
   (-872740745544433593750000000000000000000000000000000, 1, 0, 0),
   (160002470016479492187500000000000000000000000000000, 0, 0, 0)]

def win0p1 (d h k : ℝ) :=
  boxEval win0p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 8181944489479064941406250000000000000000000000000000

def win0p1Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy (.sz .pos (.sy .pos (.sz .pos (.sy .pos (.sy .pos .pos))))) (.sz .pos .pos)) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos (.sy (.sx .pos .pos) .pos)))) (.sx (.sy .pos (.sy .pos (.sz .keep (.sx (.sy (.sx (.sz .keep .pos) (.sz .keep .pos)) (.sx (.sz .keep .pos) (.sz .keep .pos))) (.sy (.sz .keep .pos) (.sx (.sz .keep .pos) .pos)))))) (.sy .pos (.sy .pos (.sy (.sz (.sz (.sx (.sx .keep .pos) .pos) .pos) .pos) (.sz (.sz (.sx (.sx .keep .pos) .pos) .pos) .pos)))))) (.sy .pos (.sz .pos .pos)))) (.sz .pos (.sx (.sz .pos (.sx (.sz .pos .pos) .pos)) .pos)))))))))

theorem win0p1Grid : gridCheck (2^384) win0p1Data ⟨48,53,64⟩ ⟨54,56,64⟩ ⟨60,63,64⟩
    win0p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win0p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win0p1 d h k ∨ rayInside (Icc (48/64:ℝ) (53/64)) (Icc (54/64:ℝ) (56/64)) (Icc (60/64:ℝ) (63/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win0p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 8181944489479064941406250000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win0p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (494/625) (1721/2000) (601/625) (17/100) = win0p1 d h k := by
  norm_num [win0p1,win0p1Data,boxEval,boxPowers,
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

theorem win0_proof {m : ℝ} (hm : m ∈ Icc (127/750:ℝ) (17/100)) :
    rayWindow m (Icc (48/64:ℝ) (53/64)) (Icc (54/64:ℝ) (56/64)) (Icc (60/64:ℝ) (63/64)) := by
  apply ray_window_at hm (show rayTrialBox (494/625) (1721/2000) (601/625) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win0p0_eq hd]
    exact win0p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win0p1_eq hd]
    exact win0p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win0p0Data
#print axioms win0p0
#print axioms win0p0Tree
#print axioms win0p0Grid
#print axioms win0p0Pos1
#print axioms win0p0_eq
#print axioms win0p1Data
#print axioms win0p1
#print axioms win0p1Tree
#print axioms win0p1Grid
#print axioms win0p1Pos1
#print axioms win0p1_eq
#print axioms win0_proof

end
end MaisO51
