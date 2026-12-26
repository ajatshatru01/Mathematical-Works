import MaisO51.GridCheck

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def rayRMData : List BoxTerm :=
  [(-162, 6, 8, 0),
   (-2160, 6, 4, 2),
   (1440, 6, 4, 1),
   (-360, 6, 4, 0),
   (-7200, 6, 0, 4),
   (9600, 6, 0, 3),
   (-5600, 6, 0, 2),
   (1600, 6, 0, 1),
   (-200, 6, 0, 0),
   (4320, 5, 4, 2),
   (-12240, 5, 4, 1),
   (3600, 5, 4, 0),
   (28800, 5, 0, 4),
   (22500, 5, 0, 3),
   (-212720, 5, 0, 2),
   (241660, 5, 0, 1),
   (-82310, 5, 0, 0),
   (9720, 4, 5, 0),
   (-2160, 4, 4, 2),
   (10800, 4, 4, 1),
   (-16416, 4, 4, 0),
   (64800, 4, 1, 2),
   (-43200, 4, 1, 1),
   (10800, 4, 1, 0),
   (-43200, 4, 0, 4),
   (-125100, 4, 0, 3),
   (1077550, 4, 0, 2),
   (-1529900, 4, 0, 1),
   (639910, 4, 0, 0),
   (-17577, 3, 4, 0),
   (-129600, 3, 1, 2),
   (367200, 3, 1, 1),
   (-108000, 3, 1, 0),
   (28800, 3, 0, 4),
   (144300, 3, 0, 3),
   (-1537740, 3, 0, 2),
   (2247840, 3, 0, 1),
   (-1008480, 3, 0, 0),
   (-66582, 2, 3, 0),
   (686475, 2, 2, 0),
   (64800, 2, 1, 2),
   (-324000, 2, 1, 1),
   (-839160, 2, 1, 0),
   (-7200, 2, 0, 4),
   (-51300, 2, 0, 3),
   (721710, 2, 0, 2),
   (-1177200, 2, 0, 1),
   (944613, 2, 0, 0),
   (-138510, 1, 1, 0),
   (-43200, 1, 0, 2),
   (216000, 1, 0, 1),
   (-61992, 1, 0, 0),
   (46170, 0, 0, 0)]

def rayRM (d h k : ℝ) :=
  boxEval rayRMData (boxPowers d) (boxPowers h) (boxPowers k) / 911250

def rayRMTree : GridProof :=
  (.sx .pos (.sy .pos (.sx .pos (.sy .pos .pos))))

theorem rayRMGrid : gridCheck (2^256) rayRMData ⟨1,0,1⟩ unitSpan unitSpan
    rayRMTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem rayRMPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < rayRM d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) rayRMGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 911250)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def rayRKData : List BoxTerm :=
  [(-162, 6, 8, 0),
   (-360, 6, 4, 4),
   (-200, 6, 0, 8),
   (10800, 5, 4, 1),
   (-7200, 5, 4, 0),
   (12000, 5, 0, 5),
   (-20330, 5, 0, 4),
   (-73980, 5, 0, 3),
   (9720, 4, 5, 0),
   (-16416, 4, 4, 0),
   (10800, 4, 1, 4),
   (-18240, 4, 0, 4),
   (744750, 4, 0, 2),
   (-129900, 4, 0, 1),
   (43300, 4, 0, 0),
   (-17577, 3, 4, 0),
   (-324000, 3, 1, 1),
   (216000, 3, 1, 0),
   (-7200, 3, 0, 4),
   (-932400, 3, 0, 1),
   (-68880, 3, 0, 0),
   (-66582, 2, 3, 0),
   (686475, 2, 2, 0),
   (-839160, 2, 1, 0),
   (216000, 2, 0, 1),
   (728613, 2, 0, 0),
   (-138510, 1, 1, 0),
   (-61992, 1, 0, 0),
   (46170, 0, 0, 0)]

def rayRK (d h k : ℝ) :=
  boxEval rayRKData (boxPowers d) (boxPowers h) (boxPowers k) / 911250

def rayRKTree : GridProof :=
  (.sz .pos (.sy .pos (.sy .pos (.sx .pos (.sz .pos (.sy .pos (.sx .pos (.sz .pos .pos))))))))

theorem rayRKGrid : gridCheck (2^256) rayRKData ⟨1,0,1⟩ unitSpan unitSpan
    rayRKTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem rayRKPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < rayRK d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) rayRKGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 911250)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def rayFMData : List BoxTerm :=
  [(-200, 6, 8, 0),
   (-2160, 6, 4, 2),
   (1440, 6, 4, 1),
   (-360, 6, 4, 0),
   (-5832, 6, 0, 4),
   (7776, 6, 0, 3),
   (-4536, 6, 0, 2),
   (1296, 6, 0, 1),
   (-162, 6, 0, 0),
   (4320, 5, 4, 2),
   (-12240, 5, 4, 1),
   (3600, 5, 4, 0),
   (23328, 5, 0, 4),
   (29322, 5, 0, 3),
   (-198936, 5, 0, 2),
   (220158, 5, 0, 1),
   (-74439, 5, 0, 0),
   (12000, 4, 5, 0),
   (-2160, 4, 4, 2),
   (10800, 4, 4, 1),
   (-18240, 4, 4, 0),
   (64800, 4, 1, 2),
   (-43200, 4, 1, 1),
   (10800, 4, 1, 0),
   (-34992, 4, 0, 4),
   (-134622, 4, 0, 3),
   (999459, 4, 0, 2),
   (-1390230, 4, 0, 1),
   (577719, 4, 0, 0),
   (-20330, 3, 4, 0),
   (-129600, 3, 1, 2),
   (367200, 3, 1, 1),
   (-108000, 3, 1, 0),
   (23328, 3, 0, 4),
   (150174, 3, 0, 3),
   (-1427166, 3, 0, 2),
   (2036736, 3, 0, 1),
   (-908352, 3, 0, 0),
   (-73980, 2, 3, 0),
   (744750, 2, 2, 0),
   (64800, 2, 1, 2),
   (-324000, 2, 1, 1),
   (-932400, 2, 1, 0),
   (-5832, 2, 0, 4),
   (-52650, 2, 0, 3),
   (674379, 2, 0, 2),
   (-1083960, 2, 0, 1),
   (944613, 2, 0, 0),
   (-129900, 1, 1, 0),
   (-43200, 1, 0, 2),
   (216000, 1, 0, 1),
   (-68880, 1, 0, 0),
   (43300, 0, 0, 0)]

def rayFM (d h k : ℝ) :=
  boxEval rayFMData (boxPowers d) (boxPowers h) (boxPowers k) / 1125000

def rayFMTree : GridProof :=
  (.sx .pos (.sy .pos (.sx .pos (.sy .pos (.sy .pos .pos)))))

theorem rayFMGrid : gridCheck (2^256) rayFMData ⟨1,0,1⟩ unitSpan unitSpan
    rayFMTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem rayFMPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < rayFM d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) rayFMGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 1125000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def rayFKData : List BoxTerm :=
  [(-200, 6, 8, 0),
   (-360, 6, 4, 4),
   (-162, 6, 0, 8),
   (10800, 5, 4, 1),
   (-7200, 5, 4, 0),
   (9720, 5, 0, 5),
   (-17577, 5, 0, 4),
   (-66582, 5, 0, 3),
   (12000, 4, 5, 0),
   (-18240, 4, 4, 0),
   (10800, 4, 1, 4),
   (-16416, 4, 0, 4),
   (686475, 4, 0, 2),
   (-138510, 4, 0, 1),
   (46170, 4, 0, 0),
   (-20330, 3, 4, 0),
   (-324000, 3, 1, 1),
   (216000, 3, 1, 0),
   (-7200, 3, 0, 4),
   (-839160, 3, 0, 1),
   (-61992, 3, 0, 0),
   (-73980, 2, 3, 0),
   (744750, 2, 2, 0),
   (-932400, 2, 1, 0),
   (216000, 2, 0, 1),
   (728613, 2, 0, 0),
   (-129900, 1, 1, 0),
   (-68880, 1, 0, 0),
   (43300, 0, 0, 0)]

def rayFK (d h k : ℝ) :=
  boxEval rayFKData (boxPowers d) (boxPowers h) (boxPowers k) / 1125000

def rayFKTree : GridProof :=
  (.sy .pos (.sz .pos (.sx .pos (.sy .pos (.sz .pos (.sx .pos (.sy .pos (.sz .pos (.sx .pos .pos)))))))))

theorem rayFKGrid : gridCheck (2^256) rayFKData ⟨1,0,1⟩ unitSpan unitSpan
    rayFKTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem rayFKPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < rayFK d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) rayFKGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 1125000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

#print axioms rayRMData
#print axioms rayRM
#print axioms rayRMTree
#print axioms rayRMGrid
#print axioms rayRMPos1
#print axioms rayRKData
#print axioms rayRK
#print axioms rayRKTree
#print axioms rayRKGrid
#print axioms rayRKPos1
#print axioms rayFMData
#print axioms rayFM
#print axioms rayFMTree
#print axioms rayFMGrid
#print axioms rayFMPos1
#print axioms rayFKData
#print axioms rayFK
#print axioms rayFKTree
#print axioms rayFKGrid
#print axioms rayFKPos1

end
end MaisO51
