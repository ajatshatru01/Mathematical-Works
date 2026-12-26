import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win5p0Data : List BoxTerm :=
  [(-78340201000000000000000000000000000000000000000000, 6, 8, 0),
   (-141012361800000000000000000000000000000000000000000, 6, 4, 4),
   (-63455562810000000000000000000000000000000000000000, 6, 0, 8),
   (4230370854000000000000000000000000000000000000000000, 5, 4, 1),
   (-2820247236000000000000000000000000000000000000000000, 5, 4, 0),
   (3807333768600000000000000000000000000000000000000000, 5, 0, 5),
   (-6218645155380000000000000000000000000000000000000000, 5, 0, 4),
   (-22082535857880000000000000000000000000000000000000000, 5, 0, 3),
   (4700412060000000000000000000000000000000000000000000, 4, 5, 0),
   (-7144626331200000000000000000000000000000000000000000, 4, 4, 0),
   (4230370854000000000000000000000000000000000000000000, 4, 1, 4),
   (-6430163698080000000000000000000000000000000000000000, 4, 0, 4),
   (218921691694500000000000000000000000000000000000000000, 4, 0, 2),
   (-34266003917400000000000000000000000000000000000000000, 4, 0, 1),
   (11422001305800000000000000000000000000000000000000000, 4, 0, 0),
   (-7222966532200000000000000000000000000000000000000000, 3, 4, 0),
   (-126911125620000000000000000000000000000000000000000000, 3, 1, 1),
   (84607417080000000000000000000000000000000000000000000, 3, 1, 0),
   (-2820247236000000000000000000000000000000000000000000, 3, 0, 4),
   (-248745806215200000000000000000000000000000000000000000, 3, 0, 1),
   (-40273130530080000000000000000000000000000000000000000, 3, 0, 0),
   (-24536150953200000000000000000000000000000000000000000, 2, 3, 0),
   (236195706015000000000000000000000000000000000000000000, 2, 2, 0),
   (-276384229128000000000000000000000000000000000000000000, 2, 1, 0),
   (84607417080000000000000000000000000000000000000000000, 2, 0, 1),
   (221359422783631487419688170126192513804098025797604041, 2, 0, 0),
   (-28672513566000000000000000000000000000000000000000000, 1, 1, 0),
   (-44747922811200000000000000000000000000000000000000000, 1, 0, 0),
   (9557504522000000000000000000000000000000000000000000, 0, 0, 0)]

def win5p0 (d h k : ℝ) :=
  boxEval win5p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 440663630625000000000000000000000000000000000000000000

def win5p0Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sz (.sx (.sx .pos .pos) .pos) (.sy (.sx .pos .pos) (.sx .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sy .pos .pos)) (.sx (.sz (.sy .pos (.sy .pos (.sx .pos (.sz .pos (.sy .pos (.sx .pos .keep)))))) (.sx .pos (.sy .pos (.sx (.sz .pos .pos) (.sy .pos (.sx (.sz (.sy .pos (.sz .keep .pos)) .pos) (.sy .pos (.sz (.sz .keep .pos) .pos)))))))) (.sz (.sx (.sy .pos (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos .pos))) (.sy .pos (.sx (.sz (.sy (.sx .pos .pos) .keep) (.sy .pos .keep)) (.sz (.sy .pos (.sx .keep .pos)) (.sy .pos (.sx .keep .pos))))))) (.sy .pos (.sz .pos .pos))) (.sy .pos (.sx (.sy .pos (.sx (.sx (.sy .pos (.sz (.sz .keep .pos) .pos)) .pos) .pos)) .pos)))))) (.sx .pos (.sz .pos (.sx (.sz (.sx .pos (.sy (.sz .pos (.sx .pos (.sx (.sy (.sy .keep .pos) .pos) (.sy (.sz .pos (.sy .keep .pos)) .pos)))) .pos)) (.sy (.sx .pos (.sz (.sx .pos (.sy (.sx (.sz (.sy .keep .pos) .pos) (.sz (.sy .keep .pos) .pos)) .pos)) .pos)) .pos)) (.sz (.sx (.sx (.sx (.sy (.sz .pos (.sy (.sz (.sy .keep .pos) (.sy .keep .pos)) .pos)) .pos) (.sz .pos (.sy (.sz (.sy (.sy .keep .pos) .pos) (.sy (.sy .keep .pos) .pos)) .pos))) (.sz .pos (.sz (.sy (.sy (.sy (.sx .keep .pos) .pos) .pos) .pos) (.sy (.sy (.sy (.sx .keep .pos) .pos) .pos) .pos)))) .pos) (.sy (.sx (.sy (.sx (.sy (.sx (.sz (.sz .keep .pos) .pos) .pos) .pos) .pos) .pos) .pos) .pos)))))))))))

theorem win5p0Grid : gridCheck (2^384) win5p0Data ⟨54,59,64⟩ ⟨55,57,64⟩ ⟨58,61,64⟩
    win5p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win5p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win5p0 d h k ∨ rayInside (Icc (54/64:ℝ) (59/64)) (Icc (55/64:ℝ) (57/64)) (Icc (58/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win5p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 440663630625000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win5p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (8851/10000) (109/125) (927/1000) (87/500) = win5p0 d h k := by
  norm_num [win5p0,win5p0Data,boxEval,boxPowers,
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

def win5p1Data : List BoxTerm :=
  [(-78340201000000000000000000000000000000000000000000, 6, 8, 0),
   (-141012361800000000000000000000000000000000000000000, 6, 4, 4),
   (-63455562810000000000000000000000000000000000000000, 6, 0, 8),
   (4230370854000000000000000000000000000000000000000000, 5, 4, 1),
   (-2820247236000000000000000000000000000000000000000000, 5, 4, 0),
   (3807333768600000000000000000000000000000000000000000, 5, 0, 5),
   (-6260948863920000000000000000000000000000000000000000, 5, 0, 4),
   (-22336358109120000000000000000000000000000000000000000, 5, 0, 3),
   (4700412060000000000000000000000000000000000000000000, 4, 5, 0),
   (-7144626331200000000000000000000000000000000000000000, 4, 4, 0),
   (4230370854000000000000000000000000000000000000000000, 4, 1, 4),
   (-6430163698080000000000000000000000000000000000000000, 4, 0, 4),
   (222094469835000000000000000000000000000000000000000000, 4, 0, 2),
   (-35535115173600000000000000000000000000000000000000000, 4, 0, 1),
   (11845038391200000000000000000000000000000000000000000, 4, 0, 0),
   (-7269970652800000000000000000000000000000000000000000, 3, 4, 0),
   (-126911125620000000000000000000000000000000000000000000, 3, 1, 1),
   (84607417080000000000000000000000000000000000000000000, 3, 1, 0),
   (-2820247236000000000000000000000000000000000000000000, 3, 0, 4),
   (-253822251240000000000000000000000000000000000000000000, 3, 0, 1),
   (-39257841525120000000000000000000000000000000000000000, 3, 0, 0),
   (-24818175676800000000000000000000000000000000000000000, 2, 3, 0),
   (239721015060000000000000000000000000000000000000000000, 2, 2, 0),
   (-282024723600000000000000000000000000000000000000000000, 2, 1, 0),
   (84607417080000000000000000000000000000000000000000000, 2, 0, 1),
   (225205818474051321423532421913295958944098025797604041, 2, 0, 0),
   (-30082637184000000000000000000000000000000000000000000, 1, 1, 0),
   (-43619823916800000000000000000000000000000000000000000, 1, 0, 0),
   (10027545728000000000000000000000000000000000000000000, 0, 0, 0)]

def win5p1 (d h k : ℝ) :=
  boxEval win5p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 440663630625000000000000000000000000000000000000000000

def win5p1Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sz (.sx (.sx .pos .pos) .pos) (.sy (.sx .pos .pos) (.sx .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sy .pos .pos)) (.sx (.sz (.sy .pos (.sy .pos (.sx .pos (.sz .pos (.sy .pos (.sx .pos .keep)))))) (.sx .pos (.sy .pos (.sx (.sz .pos .pos) (.sy .pos (.sx (.sz (.sy .pos (.sz .keep .pos)) .pos) (.sy .pos (.sz (.sz .keep .pos) .pos)))))))) (.sz (.sx (.sy .pos (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos .pos))) (.sy .pos (.sx (.sz (.sy (.sx .pos .pos) .keep) (.sy .pos .keep)) (.sz (.sy .pos (.sx .keep .pos)) (.sy .pos (.sx .keep .pos))))))) (.sy .pos (.sz .pos .pos))) (.sy .pos (.sx (.sy .pos (.sx (.sx (.sy .pos (.sz (.sz .keep .pos) .pos)) .pos) .pos)) .pos)))))) (.sx .pos (.sz .pos (.sx (.sz (.sx .pos (.sy (.sz .pos (.sx .pos (.sx (.sy (.sy .keep .pos) .pos) (.sy (.sz .pos (.sy .keep .pos)) .pos)))) .pos)) (.sy (.sx .pos (.sz (.sx .pos (.sy (.sx (.sz (.sy .keep .pos) .pos) (.sz (.sy .keep .pos) .pos)) .pos)) .pos)) .pos)) (.sz (.sx (.sx (.sx (.sy (.sz .pos (.sy (.sz (.sy .keep .pos) (.sy .keep .pos)) .pos)) .pos) (.sz .pos (.sy (.sz (.sy (.sy .keep .pos) .pos) (.sy (.sy .keep .pos) .pos)) .pos))) (.sz .pos (.sz (.sy (.sy (.sy (.sx .keep .pos) .pos) .pos) .pos) (.sy (.sy (.sy (.sx .keep .pos) .pos) .pos) .pos)))) .pos) (.sy (.sx (.sy (.sx (.sy (.sx (.sz (.sz .keep .pos) .pos) .pos) .pos) .pos) .pos) .pos) .pos)))))))))))

theorem win5p1Grid : gridCheck (2^384) win5p1Data ⟨54,59,64⟩ ⟨55,57,64⟩ ⟨58,61,64⟩
    win5p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win5p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win5p1 d h k ∨ rayInside (Icc (54/64:ℝ) (59/64)) (Icc (55/64:ℝ) (57/64)) (Icc (58/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win5p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 440663630625000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win5p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (8851/10000) (109/125) (927/1000) (22/125) = win5p1 d h k := by
  norm_num [win5p1,win5p1Data,boxEval,boxPowers,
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

theorem win5_proof {m : ℝ} (hm : m ∈ Icc (87/500:ℝ) (22/125)) :
    rayWindow m (Icc (54/64:ℝ) (59/64)) (Icc (55/64:ℝ) (57/64)) (Icc (58/64:ℝ) (61/64)) := by
  apply ray_window_at hm (show rayTrialBox (8851/10000) (109/125) (927/1000) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win5p0_eq hd]
    exact win5p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win5p1_eq hd]
    exact win5p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win5p0Data
#print axioms win5p0
#print axioms win5p0Tree
#print axioms win5p0Grid
#print axioms win5p0Pos1
#print axioms win5p0_eq
#print axioms win5p1Data
#print axioms win5p1
#print axioms win5p1Tree
#print axioms win5p1Grid
#print axioms win5p1Pos1
#print axioms win5p1_eq
#print axioms win5_proof

end
end MaisO51
