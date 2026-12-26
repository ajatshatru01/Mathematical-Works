import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win4p0Data : List BoxTerm :=
  [(-6952285766601562500000000000000000000000000, 6, 8, 0),
   (-12514114379882812500000000000000000000000000, 6, 4, 4),
   (-5631351470947265625000000000000000000000000, 6, 0, 8),
   (375423431396484375000000000000000000000000000, 5, 4, 1),
   (-250282287597656250000000000000000000000000000, 5, 4, 0),
   (337881088256835937500000000000000000000000000, 5, 0, 5),
   (-549056768417358398437500000000000000000000000, 5, 0, 4),
   (-1942816257476806640625000000000000000000000000, 5, 0, 3),
   (417137145996093750000000000000000000000000000, 4, 5, 0),
   (-634048461914062500000000000000000000000000000, 4, 4, 0),
   (375423431396484375000000000000000000000000000, 4, 1, 4),
   (-570643615722656250000000000000000000000000000, 4, 0, 4),
   (19216986894607543945312500000000000000000000000, 4, 0, 2),
   (-2956459522247314453125000000000000000000000000, 4, 0, 1),
   (985486507415771484375000000000000000000000000, 4, 0, 0),
   (-637872219085693359375000000000000000000000000, 3, 4, 0),
   (-11262702941894531250000000000000000000000000000, 3, 1, 1),
   (7508468627929687500000000000000000000000000000, 3, 1, 0),
   (-250282287597656250000000000000000000000000000, 3, 0, 4),
   (-21737016677856445312500000000000000000000000000, 3, 0, 1),
   (-3641607284545898437500000000000000000000000000, 3, 0, 0),
   (-2158684730529785156250000000000000000000000000, 2, 3, 0),
   (20726501941680908203125000000000000000000000000, 2, 2, 0),
   (-24152240753173828125000000000000000000000000000, 2, 1, 0),
   (7508468627929687500000000000000000000000000000, 2, 0, 1),
   (19391774583204547308443580824017014327011183089, 2, 0, 0),
   (-2450680732727050781250000000000000000000000000, 1, 1, 0),
   (-4046230316162109375000000000000000000000000000, 1, 0, 0),
   (816893577575683593750000000000000000000000000, 0, 0, 0)]

def win4p0 (d h k : ℝ) :=
  boxEval win4p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 39106607437133789062500000000000000000000000000

def win4p0Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sz (.sx (.sx .pos .pos) .pos) (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sy .pos .pos)) (.sx (.sz (.sy .pos (.sy .pos (.sx .pos (.sy (.sz .pos (.sx .pos .keep)) (.sz .pos (.sx (.sz .pos (.sx .pos .keep)) .keep)))))) (.sx (.sy .pos .pos) (.sy .pos (.sx (.sy .pos (.sz (.sy .pos (.sz (.sx .pos .keep) (.sx .pos .pos))) .pos)) (.sy .pos (.sy .pos (.sz (.sx (.sz .keep .pos) (.sz .keep .pos)) .pos))))))) (.sz (.sy .pos (.sz (.sx (.sy .pos (.sx .pos .pos)) .pos) (.sx (.sy .pos (.sz (.sy (.sx .keep .pos) (.sx .keep .pos)) (.sy .pos (.sx .keep .pos)))) .pos))) (.sy .pos (.sy .pos .pos)))))) (.sx .pos (.sz .pos (.sx (.sz (.sx .pos (.sz .pos (.sx .pos (.sx .pos (.sz .pos (.sy (.sy (.sy .keep .pos) .pos) .pos)))))) (.sx .pos (.sx (.sz .pos .pos) (.sz (.sx (.sz (.sy (.sy (.sy .keep .pos) .pos) .pos) .pos) (.sz (.sy (.sy (.sy .keep .pos) .pos) .pos) .pos)) .pos)))) (.sz (.sz .pos (.sx (.sz .pos .pos) .pos)) .pos))))))))))

theorem win4p0Grid : gridCheck (2^384) win4p0Data ⟨53,58,64⟩ ⟨54,57,64⟩ ⟨58,61,64⟩
    win4p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win4p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win4p0 d h k ∨ rayInside (Icc (53/64:ℝ) (58/64)) (Icc (54/64:ℝ) (57/64)) (Icc (58/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win4p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 39106607437133789062500000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win4p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (108/125) (8669/10000) (9319/10000) (69/400) = win4p0 d h k := by
  norm_num [win4p0,win4p0Data,boxEval,boxPowers,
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

def win4p1Data : List BoxTerm :=
  [(-6952285766601562500000000000000000000000000, 6, 8, 0),
   (-12514114379882812500000000000000000000000000, 6, 4, 4),
   (-5631351470947265625000000000000000000000000, 6, 0, 8),
   (375423431396484375000000000000000000000000000, 5, 4, 1),
   (-250282287597656250000000000000000000000000000, 5, 4, 0),
   (337881088256835937500000000000000000000000000, 5, 0, 5),
   (-551872444152832031250000000000000000000000000, 5, 0, 4),
   (-1959710311889648437500000000000000000000000000, 5, 0, 3),
   (417137145996093750000000000000000000000000000, 4, 5, 0),
   (-634048461914062500000000000000000000000000000, 4, 4, 0),
   (375423431396484375000000000000000000000000000, 4, 1, 4),
   (-570643615722656250000000000000000000000000000, 4, 0, 4),
   (19428162574768066406250000000000000000000000000, 4, 0, 2),
   (-3040929794311523437500000000000000000000000000, 4, 0, 1),
   (1013643264770507812500000000000000000000000000, 4, 0, 0),
   (-641000747680664062500000000000000000000000000, 3, 4, 0),
   (-11262702941894531250000000000000000000000000000, 3, 1, 1),
   (7508468627929687500000000000000000000000000000, 3, 1, 0),
   (-250282287597656250000000000000000000000000000, 3, 0, 4),
   (-22074897766113281250000000000000000000000000000, 3, 0, 1),
   (-3574031066894531250000000000000000000000000000, 3, 0, 0),
   (-2177455902099609375000000000000000000000000000, 2, 3, 0),
   (20961141586303710937500000000000000000000000000, 2, 2, 0),
   (-24527664184570312500000000000000000000000000000, 2, 1, 0),
   (7508468627929687500000000000000000000000000000, 2, 0, 1),
   (19644699915648102960215275637122483077011183089, 2, 0, 0),
   (-2544536590576171875000000000000000000000000000, 1, 1, 0),
   (-3971145629882812500000000000000000000000000000, 1, 0, 0),
   (848178863525390625000000000000000000000000000, 0, 0, 0)]

def win4p1 (d h k : ℝ) :=
  boxEval win4p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 39106607437133789062500000000000000000000000000

def win4p1Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sz (.sx (.sx .pos .pos) .pos) (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sy .pos .pos)) (.sx (.sz (.sy .pos (.sy .pos (.sx .pos (.sy (.sz .pos (.sx .pos .keep)) (.sz .pos (.sx (.sz .pos (.sx .pos .keep)) .keep)))))) (.sx (.sy .pos .pos) (.sy .pos (.sx (.sy .pos (.sz (.sy .pos (.sz (.sx .pos .keep) (.sx .pos .pos))) .pos)) (.sy .pos (.sy .pos (.sz (.sx (.sz .keep .pos) (.sz .keep .pos)) .pos))))))) (.sz (.sy .pos (.sz (.sx (.sy .pos (.sx .pos .pos)) .pos) (.sx (.sy .pos (.sz (.sy (.sx .keep .pos) (.sx .keep .pos)) (.sy .pos (.sx .keep .pos)))) .pos))) (.sy .pos (.sy .pos .pos)))))) (.sx .pos (.sz .pos (.sx (.sz (.sx .pos (.sz .pos (.sx .pos (.sx .pos (.sz .pos (.sy (.sy (.sy .keep .pos) .pos) .pos)))))) (.sx .pos (.sx (.sz .pos .pos) (.sz (.sx (.sz (.sy (.sy (.sy .keep .pos) .pos) .pos) .pos) (.sz (.sy (.sy (.sy .keep .pos) .pos) .pos) .pos)) .pos)))) (.sz (.sz .pos (.sx (.sz .pos .pos) .pos)) .pos))))))))))

theorem win4p1Grid : gridCheck (2^384) win4p1Data ⟨53,58,64⟩ ⟨54,57,64⟩ ⟨58,61,64⟩
    win4p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win4p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win4p1 d h k ∨ rayInside (Icc (53/64:ℝ) (58/64)) (Icc (54/64:ℝ) (57/64)) (Icc (58/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win4p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 39106607437133789062500000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win4p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (108/125) (8669/10000) (9319/10000) (87/500) = win4p1 d h k := by
  norm_num [win4p1,win4p1Data,boxEval,boxPowers,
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

theorem win4_proof {m : ℝ} (hm : m ∈ Icc (69/400:ℝ) (87/500)) :
    rayWindow m (Icc (53/64:ℝ) (58/64)) (Icc (54/64:ℝ) (57/64)) (Icc (58/64:ℝ) (61/64)) := by
  apply ray_window_at hm (show rayTrialBox (108/125) (8669/10000) (9319/10000) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win4p0_eq hd]
    exact win4p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win4p1_eq hd]
    exact win4p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win4p0Data
#print axioms win4p0
#print axioms win4p0Tree
#print axioms win4p0Grid
#print axioms win4p0Pos1
#print axioms win4p0_eq
#print axioms win4p1Data
#print axioms win4p1
#print axioms win4p1Tree
#print axioms win4p1Grid
#print axioms win4p1Pos1
#print axioms win4p1_eq
#print axioms win4_proof

end
end MaisO51
