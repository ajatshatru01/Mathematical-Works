import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win10p0Data : List BoxTerm :=
  [(-586899633789062500000000000000000000000000000000000000, 6, 8, 0),
   (-1056419340820312500000000000000000000000000000000000000, 6, 4, 4),
   (-475388703369140625000000000000000000000000000000000000, 6, 0, 8),
   (31692580224609375000000000000000000000000000000000000000, 5, 4, 1),
   (-21128386816406250000000000000000000000000000000000000000, 5, 4, 0),
   (28523322202148437500000000000000000000000000000000000000, 5, 0, 5),
   (-50391202557128906250000000000000000000000000000000000000, 5, 0, 4),
   (-188253926534179687500000000000000000000000000000000000000, 5, 0, 3),
   (35213978027343750000000000000000000000000000000000000000, 4, 5, 0),
   (-53525246601562500000000000000000000000000000000000000000, 4, 4, 0),
   (31692580224609375000000000000000000000000000000000000000, 4, 1, 4),
   (-48172721941406250000000000000000000000000000000000000000, 4, 0, 4),
   (1925324248645019531250000000000000000000000000000000000000, 4, 0, 2),
   (-370803188627929687500000000000000000000000000000000000000, 4, 0, 1),
   (123601062875976562500000000000000000000000000000000000000, 4, 0, 0),
   (-58337823598632812500000000000000000000000000000000000000, 3, 4, 0),
   (-950777406738281250000000000000000000000000000000000000000, 3, 1, 1),
   (633851604492187500000000000000000000000000000000000000000, 3, 1, 0),
   (-21128386816406250000000000000000000000000000000000000000, 3, 0, 4),
   (-2319896872441406250000000000000000000000000000000000000000, 3, 0, 1),
   (-210438732691406250000000000000000000000000000000000000000, 3, 0, 0),
   (-209171029482421875000000000000000000000000000000000000000, 2, 3, 0),
   (2086428198120117187500000000000000000000000000000000000000, 2, 2, 0),
   (-2577663191601562500000000000000000000000000000000000000000, 2, 1, 0),
   (633851604492187500000000000000000000000000000000000000000, 2, 0, 1),
   (2019141115750141671106207230854884935391967982403988576929, 2, 0, 0),
   (-341575586865234375000000000000000000000000000000000000000, 1, 1, 0),
   (-233820814101562500000000000000000000000000000000000000000, 1, 0, 0),
   (113858528955078125000000000000000000000000000000000000000, 0, 0, 0)]

def win10p0 (d h k : ℝ) :=
  boxEval win10p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 3301310440063476562500000000000000000000000000000000000000

def win10p0Tree : GridProof :=
  (.sy .pos (.sz .pos (.sx .pos (.sy .pos (.sy (.sz .pos .pos) (.sz .pos (.sx .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sx .pos (.sx (.sz .pos (.sy .pos (.sz .pos (.sy .pos .keep)))) (.sz .pos (.sy .pos (.sy .pos (.sz .pos .keep))))))) (.sx .pos (.sz (.sx (.sz (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))) (.sz (.sx (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))) (.sx (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))))) (.sx (.sx .pos (.sy .pos (.sy .pos .keep))) (.sy .pos (.sy .pos .keep))))))) (.sx .pos (.sz (.sx .pos (.sx .pos (.sx (.sy (.sy (.sz .pos (.sz .pos .keep)) .pos) .pos) (.sy (.sy (.sz .pos (.sz .pos .keep)) .pos) .pos)))) (.sx (.sy (.sz .pos .pos) .pos) (.sz (.sy .keep (.sx .pos (.sx (.sy .keep .pos) (.sy .keep .pos)))) (.sy .keep (.sx (.sz (.sy .keep .pos) (.sy .keep .pos)) (.sx (.sz (.sy .keep .pos) (.sy .keep .pos)) (.sz (.sy .keep .pos) .pos)))))))))))))))))

theorem win10p0Grid : gridCheck (2^384) win10p0Data ⟨60,64,64⟩ ⟨59,63,64⟩ ⟨59,64,64⟩
    win10p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win10p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win10p0 d h k ∨ rayInside (Icc (60/64:ℝ) (64/64)) (Icc (59/64:ℝ) (63/64)) (Icc (59/64:ℝ) (64/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win10p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 3301310440063476562500000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win10p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (4903/5000) (1191/1250) (4817/5000) (99/500) = win10p0 d h k := by
  norm_num [win10p0,win10p0Data,boxEval,boxPowers,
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

def win10p1Data : List BoxTerm :=
  [(-586899633789062500000000000000000000000000000000000000, 6, 8, 0),
   (-1056419340820312500000000000000000000000000000000000000, 6, 4, 4),
   (-475388703369140625000000000000000000000000000000000000, 6, 0, 8),
   (31692580224609375000000000000000000000000000000000000000, 5, 4, 1),
   (-21128386816406250000000000000000000000000000000000000000, 5, 4, 0),
   (28523322202148437500000000000000000000000000000000000000, 5, 0, 5),
   (-51579674315551757812500000000000000000000000000000000000, 5, 0, 4),
   (-195384757084716796875000000000000000000000000000000000000, 5, 0, 3),
   (35213978027343750000000000000000000000000000000000000000, 4, 5, 0),
   (-53525246601562500000000000000000000000000000000000000000, 4, 4, 0),
   (31692580224609375000000000000000000000000000000000000000, 4, 1, 4),
   (-48172721941406250000000000000000000000000000000000000000, 4, 0, 4),
   (2014459630526733398437500000000000000000000000000000000000, 4, 0, 2),
   (-406457341380615234375000000000000000000000000000000000000, 4, 0, 1),
   (135485780460205078125000000000000000000000000000000000000, 4, 0, 0),
   (-59658347774658203125000000000000000000000000000000000000, 3, 4, 0),
   (-950777406738281250000000000000000000000000000000000000000, 3, 1, 1),
   (633851604492187500000000000000000000000000000000000000000, 3, 1, 0),
   (-21128386816406250000000000000000000000000000000000000000, 3, 0, 4),
   (-2462513483452148437500000000000000000000000000000000000000, 3, 0, 1),
   (-181915410489257812500000000000000000000000000000000000000, 3, 0, 0),
   (-217094174538574218750000000000000000000000000000000000000, 2, 3, 0),
   (2185467511322021484375000000000000000000000000000000000000, 2, 2, 0),
   (-2736126092724609375000000000000000000000000000000000000000, 2, 1, 0),
   (633851604492187500000000000000000000000000000000000000000, 2, 0, 1),
   (2136363611734001956925449646118306772446655482403988576929, 2, 0, 0),
   (-381191312145996093750000000000000000000000000000000000000, 1, 1, 0),
   (-202128233876953125000000000000000000000000000000000000000, 1, 0, 0),
   (127063770715332031250000000000000000000000000000000000000, 0, 0, 0)]

def win10p1 (d h k : ℝ) :=
  boxEval win10p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 3301310440063476562500000000000000000000000000000000000000

def win10p1Tree : GridProof :=
  (.sy .pos (.sz .pos (.sx .pos (.sy .pos (.sy (.sz .pos .pos) (.sz .pos (.sx .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos (.sx .pos (.sx (.sz .pos (.sy .pos (.sz .pos (.sy .pos .keep)))) (.sz .pos (.sy .pos (.sy .pos (.sz .pos .keep))))))) (.sx .pos (.sz (.sx (.sz (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))) (.sz (.sx (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))) (.sx (.sy .pos (.sy .pos .keep)) (.sy .pos (.sy .pos .keep))))) (.sx (.sx .pos (.sy .pos (.sy .pos .keep))) (.sy .pos (.sy .pos .keep))))))) (.sx .pos (.sz (.sx .pos (.sx .pos (.sx (.sy (.sy (.sz .pos (.sz .pos .keep)) .pos) .pos) (.sy (.sy (.sz .pos (.sz .pos .keep)) .pos) .pos)))) (.sx (.sy (.sz .pos .pos) .pos) (.sz (.sy .keep (.sx .pos (.sx (.sy .keep .pos) (.sy .keep .pos)))) (.sy .keep (.sx (.sz (.sy .keep .pos) (.sy .keep .pos)) (.sx (.sz (.sy .keep .pos) (.sy .keep .pos)) (.sz (.sy .keep .pos) .pos)))))))))))))))))

theorem win10p1Grid : gridCheck (2^384) win10p1Data ⟨60,64,64⟩ ⟨59,63,64⟩ ⟨59,64,64⟩
    win10p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win10p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win10p1 d h k ∨ rayInside (Icc (60/64:ℝ) (64/64)) (Icc (59/64:ℝ) (63/64)) (Icc (59/64:ℝ) (64/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win10p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 3301310440063476562500000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win10p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (4903/5000) (1191/1250) (4817/5000) (411/2000) = win10p1 d h k := by
  norm_num [win10p1,win10p1Data,boxEval,boxPowers,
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

theorem win10_proof {m : ℝ} (hm : m ∈ Icc (99/500:ℝ) (411/2000)) :
    rayWindow m (Icc (60/64:ℝ) (64/64)) (Icc (59/64:ℝ) (63/64)) (Icc (59/64:ℝ) (64/64)) := by
  apply ray_window_at hm (show rayTrialBox (4903/5000) (1191/1250) (4817/5000) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win10p0_eq hd]
    exact win10p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win10p1_eq hd]
    exact win10p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win10p0Data
#print axioms win10p0
#print axioms win10p0Tree
#print axioms win10p0Grid
#print axioms win10p0Pos1
#print axioms win10p0_eq
#print axioms win10p1Data
#print axioms win10p1
#print axioms win10p1Tree
#print axioms win10p1Grid
#print axioms win10p1Pos1
#print axioms win10p1_eq
#print axioms win10_proof

end
end MaisO51
