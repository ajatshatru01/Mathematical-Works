import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win6p0Data : List BoxTerm :=
  [(-122638320922851562500000000000000000000000000000000, 6, 8, 0),
   (-220748977661132812500000000000000000000000000000000, 6, 4, 4),
   (-99337039947509765625000000000000000000000000000000, 6, 0, 8),
   (6622469329833984375000000000000000000000000000000000, 5, 4, 1),
   (-4414979553222656250000000000000000000000000000000000, 5, 4, 0),
   (5960222396850585937500000000000000000000000000000000, 5, 0, 5),
   (-9801254608154296875000000000000000000000000000000000, 5, 0, 4),
   (-34966638061523437500000000000000000000000000000000000, 5, 0, 3),
   (7358299255371093750000000000000000000000000000000000, 4, 5, 0),
   (-11184614868164062500000000000000000000000000000000000, 4, 4, 0),
   (6622469329833984375000000000000000000000000000000000, 4, 1, 4),
   (-10066153381347656250000000000000000000000000000000000, 4, 0, 4),
   (347679639816284179687500000000000000000000000000000000, 4, 0, 2),
   (-55628742370605468750000000000000000000000000000000000, 4, 0, 1),
   (18542914123535156250000000000000000000000000000000000, 4, 0, 0),
   (-11380836181640625000000000000000000000000000000000000, 3, 4, 0),
   (-198674079895019531250000000000000000000000000000000000, 3, 1, 1),
   (132449386596679687500000000000000000000000000000000000, 3, 1, 0),
   (-4414979553222656250000000000000000000000000000000000, 3, 0, 4),
   (-397348159790039062500000000000000000000000000000000000, 3, 0, 1),
   (-61456515380859375000000000000000000000000000000000000, 3, 0, 0),
   (-38851820068359375000000000000000000000000000000000000, 2, 3, 0),
   (375273262023925781250000000000000000000000000000000000, 2, 2, 0),
   (-441497955322265625000000000000000000000000000000000000, 2, 1, 0),
   (132449386596679687500000000000000000000000000000000000, 2, 0, 1),
   (352541681505323195093670766870407669162814851586581001, 2, 0, 0),
   (-47093115234375000000000000000000000000000000000000000, 1, 1, 0),
   (-68285017089843750000000000000000000000000000000000000, 1, 0, 0),
   (15697705078125000000000000000000000000000000000000000, 0, 0, 0)]

def win6p0 (d h k : ℝ) :=
  boxEval win6p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 689840555191040039062500000000000000000000000000000000

def win6p0Tree : GridProof :=
  (.sy .pos (.sz (.sx .pos .pos) (.sy (.sx .pos .pos) (.sx .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sx .pos .pos)) (.sx (.sz (.sx .pos (.sz .pos (.sy .pos (.sx .pos (.sy .pos (.sz .pos (.sx .pos (.sy .pos .keep)))))))) (.sz (.sz (.sx .pos (.sy .pos (.sy .pos (.sx .pos (.sy .pos (.sx .pos .keep)))))) .pos) .pos)) (.sz (.sx (.sz (.sy .pos (.sx (.sy .pos (.sy .pos .pos)) (.sy .pos (.sy .pos (.sx (.sz .pos .keep) (.sz .pos .keep)))))) (.sx (.sy .pos (.sz (.sy .pos (.sx (.sy .pos .keep) (.sy .pos .keep))) (.sx (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))))) (.sy .pos (.sy .pos (.sz (.sy .pos .keep) (.sy .pos .keep)))))) (.sy .pos (.sz .pos (.sz .pos .pos)))) (.sx (.sx (.sx (.sy .pos (.sz (.sy .pos (.sy .pos (.sz .keep .pos))) .pos)) (.sy .pos (.sy .pos (.sz (.sy .pos (.sz .keep .pos)) .pos)))) .pos) .pos))))) (.sx .pos (.sz (.sx .pos .pos) (.sx (.sz (.sy (.sy (.sy (.sx .pos (.sz .pos (.sx .pos (.sz .pos (.sx .pos .keep))))) .pos) .pos) .pos) (.sy (.sx .pos (.sy (.sz (.sy (.sz (.sx .pos (.sx .pos .keep)) .pos) .pos) .pos) .pos)) .pos)) (.sz (.sx (.sy (.sy (.sz (.sx .pos (.sy (.sx .pos (.sz .pos .keep)) .pos)) .keep) .pos) .pos) (.sy (.sz (.sy (.sy (.sx (.sx (.sz .pos .keep) .pos) .pos) .pos) .pos) (.sy (.sy (.sz (.sx (.sx .keep .pos) .pos) .pos) .pos) .pos)) .pos)) (.sy (.sx (.sy (.sx (.sy (.sx (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos)) (.sz (.sx (.sz .keep .pos) (.sz .keep .pos)) .pos)) (.sy (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos))) .pos) .pos) .pos)))))))))))

theorem win6p0Grid : gridCheck (2^384) win6p0Data ⟨55,61,64⟩ ⟨55,58,64⟩ ⟨57,61,64⟩
    win6p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win6p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win6p0 d h k ∨ rayInside (Icc (55/64:ℝ) (61/64)) (Icc (55/64:ℝ) (58/64)) (Icc (57/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win6p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 689840555191040039062500000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win6p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (567/625) (8799/10000) (578/625) (22/125) = win6p0 d h k := by
  norm_num [win6p0,win6p0Data,boxEval,boxPowers,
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

def win6p1Data : List BoxTerm :=
  [(-122638320922851562500000000000000000000000000000000, 6, 8, 0),
   (-220748977661132812500000000000000000000000000000000, 6, 4, 4),
   (-99337039947509765625000000000000000000000000000000, 6, 0, 8),
   (6622469329833984375000000000000000000000000000000000, 5, 4, 1),
   (-4414979553222656250000000000000000000000000000000000, 5, 4, 0),
   (5960222396850585937500000000000000000000000000000000, 5, 0, 5),
   (-9900591648101806640625000000000000000000000000000000, 5, 0, 4),
   (-35562660301208496093750000000000000000000000000000000, 5, 0, 3),
   (7358299255371093750000000000000000000000000000000000, 4, 5, 0),
   (-11184614868164062500000000000000000000000000000000000, 4, 4, 0),
   (6622469329833984375000000000000000000000000000000000, 4, 1, 4),
   (-10066153381347656250000000000000000000000000000000000, 4, 0, 4),
   (355129917812347412109375000000000000000000000000000000, 4, 0, 2),
   (-58608853569030761718750000000000000000000000000000000, 4, 0, 1),
   (19536284523010253906250000000000000000000000000000000, 4, 0, 0),
   (-11491210670471191406250000000000000000000000000000000, 3, 4, 0),
   (-198674079895019531250000000000000000000000000000000000, 3, 1, 1),
   (132449386596679687500000000000000000000000000000000000, 3, 1, 0),
   (-4414979553222656250000000000000000000000000000000000, 3, 0, 4),
   (-409268604583740234375000000000000000000000000000000000, 3, 0, 1),
   (-59072426422119140625000000000000000000000000000000000, 3, 0, 0),
   (-39514067001342773437500000000000000000000000000000000, 2, 3, 0),
   (383551348686218261718750000000000000000000000000000000, 2, 2, 0),
   (-454742893981933593750000000000000000000000000000000000, 2, 1, 0),
   (132449386596679687500000000000000000000000000000000000, 2, 0, 1),
   (361699418995092166962275817992173953537814851586581001, 2, 0, 0),
   (-50404349899291992187500000000000000000000000000000000, 1, 1, 0),
   (-65636029357910156250000000000000000000000000000000000, 1, 0, 0),
   (16801449966430664062500000000000000000000000000000000, 0, 0, 0)]

def win6p1 (d h k : ℝ) :=
  boxEval win6p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 689840555191040039062500000000000000000000000000000000

def win6p1Tree : GridProof :=
  (.sy .pos (.sz (.sx .pos .pos) (.sy (.sx .pos .pos) (.sx .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sx .pos .pos)) (.sx (.sz (.sx .pos (.sz .pos (.sy .pos (.sx .pos (.sy .pos (.sz .pos (.sx .pos (.sy .pos .keep)))))))) (.sz (.sz (.sx .pos (.sy .pos (.sy .pos (.sx .pos (.sy .pos (.sx .pos .keep)))))) .pos) .pos)) (.sz (.sx (.sz (.sy .pos (.sx (.sy .pos (.sy .pos .pos)) (.sy .pos (.sy .pos (.sx (.sz .pos .keep) (.sz .pos .keep)))))) (.sx (.sy .pos (.sz (.sy .pos (.sx (.sy .pos .keep) (.sy .pos .keep))) (.sx (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))))) (.sy .pos (.sy .pos (.sz (.sy .pos .keep) (.sy .pos .keep)))))) (.sy .pos (.sz .pos (.sz .pos .pos)))) (.sx (.sx (.sx (.sy .pos (.sz (.sy .pos (.sy .pos (.sz .keep .pos))) .pos)) (.sy .pos (.sy .pos (.sz (.sy .pos (.sz .keep .pos)) .pos)))) .pos) .pos))))) (.sx .pos (.sz (.sx .pos .pos) (.sx (.sz (.sy (.sy (.sy (.sx .pos (.sz .pos (.sx .pos (.sz .pos (.sx .pos .keep))))) .pos) .pos) .pos) (.sy (.sx .pos (.sy (.sz (.sy (.sz (.sx .pos (.sx .pos .keep)) .pos) .pos) .pos) .pos)) .pos)) (.sz (.sx (.sy (.sy (.sz (.sx .pos (.sy (.sx .pos (.sz .pos .keep)) .pos)) .keep) .pos) .pos) (.sy (.sz (.sy (.sy (.sx (.sx (.sz .pos .keep) .pos) .pos) .pos) .pos) (.sy (.sy (.sz (.sx (.sx .keep .pos) .pos) .pos) .pos) .pos)) .pos)) (.sy (.sx (.sy (.sx (.sy (.sx (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos)) (.sz (.sx (.sz .keep .pos) (.sz .keep .pos)) .pos)) (.sy (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos))) .pos) .pos) .pos)))))))))))

theorem win6p1Grid : gridCheck (2^384) win6p1Data ⟨55,61,64⟩ ⟨55,58,64⟩ ⟨57,61,64⟩
    win6p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win6p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win6p1 d h k ∨ rayInside (Icc (55/64:ℝ) (61/64)) (Icc (55/64:ℝ) (58/64)) (Icc (57/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win6p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 689840555191040039062500000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win6p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (567/625) (8799/10000) (578/625) (179/1000) = win6p1 d h k := by
  norm_num [win6p1,win6p1Data,boxEval,boxPowers,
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

theorem win6_proof {m : ℝ} (hm : m ∈ Icc (22/125:ℝ) (179/1000)) :
    rayWindow m (Icc (55/64:ℝ) (61/64)) (Icc (55/64:ℝ) (58/64)) (Icc (57/64:ℝ) (61/64)) := by
  apply ray_window_at hm (show rayTrialBox (567/625) (8799/10000) (578/625) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win6p0_eq hd]
    exact win6p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win6p1_eq hd]
    exact win6p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win6p0Data
#print axioms win6p0
#print axioms win6p0Tree
#print axioms win6p0Grid
#print axioms win6p0Pos1
#print axioms win6p0_eq
#print axioms win6p1Data
#print axioms win6p1
#print axioms win6p1Tree
#print axioms win6p1Grid
#print axioms win6p1Pos1
#print axioms win6p1_eq
#print axioms win6_proof

end
end MaisO51
