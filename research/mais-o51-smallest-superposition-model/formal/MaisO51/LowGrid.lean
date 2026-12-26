import MaisO51.GridCheck

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

def lcRAData : List BoxTerm :=
  [(-24009519802401, 6, 8, 0),
   (-260677393200000, 5, 4, 0),
   (823183536082320, 4, 5, 0),
   (-535069298453508, 4, 4, 0),
   (782032179600000, 4, 0, 0),
   (-1097580654883692, 3, 4, 0),
   (4468755312000000, 3, 1, 0),
   (-2904690952800000, 3, 0, 0),
   (-940785652849392, 2, 3, 0),
   (6383936160000000, 2, 2, 0),
   (-8299117008000000, 2, 1, 0),
   (3035898504766204, 2, 0, 0),
   (-44687553120, 1, 1, 0),
   (29046909528, 1, 0, 0),
   (14895851040, 0, 0, 0)]

def lcRA (d h k : ℝ) :=
  boxEval lcRAData (boxPowers d) (boxPowers h) (boxPowers k) / 14399712001440000

def lcRATree : GridProof :=
  (.sy .pos (.sy .pos (.sx (.sx .pos .pos) .pos)))

theorem lcRAGrid : gridCheck (2^256) lcRAData ⟨1,0,1⟩ unitSpan unitSpan
    lcRATree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcRAPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcRA d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcRAGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 14399712001440000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def lcRMData : List BoxTerm :=
  [(-24009519802401, 6, 8, 0),
   (-288117118800000, 6, 4, 2),
   (192078079200000, 6, 4, 1),
   (-48019519800000, 6, 4, 0),
   (-864360000000000, 6, 0, 4),
   (1152480000000000, 6, 0, 3),
   (-672280000000000, 6, 0, 2),
   (192080000000000, 6, 0, 1),
   (-24010000000000, 6, 0, 0),
   (576234237600000, 5, 4, 2),
   (-1015269847200000, 5, 4, 1),
   (274397256000000, 5, 4, 0),
   (3457440000000000, 5, 0, 4),
   (-3614256464000000, 5, 0, 3),
   (-3041887895200000, 5, 0, 2),
   (5538933657600000, 5, 0, 1),
   (-1997232179600000, 5, 0, 0),
   (823183536082320, 4, 5, 0),
   (-288117118800000, 4, 4, 2),
   (823191768000000, 4, 4, 1),
   (-1070143947653508, 4, 4, 0),
   (4939150608000000, 4, 1, 2),
   (-3292767072000000, 4, 1, 1),
   (823191768000000, 4, 1, 0),
   (-5186160000000000, 4, 0, 4),
   (3927889392000000, 4, 0, 3),
   (15119617335200000, 4, 0, 2),
   (-23391103332800000, 4, 0, 1),
   (9077007718800000, 4, 0, 0),
   (-1385697773683692, 3, 4, 0),
   (-9878301216000000, 3, 1, 2),
   (17404625952000000, 3, 1, 1),
   (-4703952960000000, 3, 1, 0),
   (3457440000000000, 3, 0, 4),
   (-1622929392000000, 3, 0, 3),
   (-21717218056800000, 3, 0, 2),
   (28154467723200000, 3, 0, 1),
   (-11752685464800000, 3, 0, 0),
   (-1434700713649392, 2, 3, 0),
   (13439865600000000, 2, 2, 0),
   (4939150608000000, 2, 1, 2),
   (-14111858880000000, 2, 1, 1),
   (-8299117008000000, 2, 1, 0),
   (-864360000000000, 2, 0, 4),
   (156816464000000, 2, 0, 3),
   (13604535688800000, 2, 0, 2),
   (-19902283968000000, 2, 0, 1),
   (13590160732366204, 2, 0, 0),
   (-4939195295553120, 1, 1, 0),
   (-3292767072000000, 1, 0, 2),
   (9407905920000000, 1, 0, 1),
   (-2904661905890472, 1, 0, 0),
   (1646398431851040, 0, 0, 0)]

def lcRM (d h k : ℝ) :=
  boxEval lcRMData (boxPowers d) (boxPowers h) (boxPowers k) / 14399712001440000

def lcRMTree : GridProof :=
  .pos

theorem lcRMGrid : gridCheck (2^256) lcRMData ⟨1,0,1⟩ unitSpan unitSpan
    lcRMTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcRMPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcRM d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcRMGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 14399712001440000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def lcRKData : List BoxTerm :=
  [(-24009519802401, 6, 8, 0),
   (-48019519800000, 6, 4, 4),
   (-24010000000000, 6, 0, 8),
   (823191768000000, 5, 4, 1),
   (-548794512000000, 5, 4, 0),
   (823200000000000, 5, 0, 5),
   (-1385717118800000, 5, 0, 4),
   (-1434715060800000, 5, 0, 3),
   (823183536082320, 4, 5, 0),
   (-1070143947653508, 4, 4, 0),
   (823191768000000, 4, 1, 4),
   (-1070154649200000, 4, 0, 4),
   (13439929440000000, 4, 0, 2),
   (-4939150608000000, 4, 0, 1),
   (1646383536000000, 4, 0, 0),
   (-1385697773683692, 3, 4, 0),
   (-14111858880000000, 3, 1, 1),
   (9407905920000000, 3, 1, 0),
   (-548794512000000, 3, 0, 4),
   (-8299200000000000, 3, 0, 1),
   (-2904690952800000, 3, 0, 0),
   (-1434700713649392, 2, 3, 0),
   (13439865600000000, 2, 2, 0),
   (-8299117008000000, 2, 1, 0),
   (9407905920000000, 2, 0, 1),
   (4182254812366204, 2, 0, 0),
   (-4939195295553120, 1, 1, 0),
   (-2904661905890472, 1, 0, 0),
   (1646398431851040, 0, 0, 0)]

def lcRK (d h k : ℝ) :=
  boxEval lcRKData (boxPowers d) (boxPowers h) (boxPowers k) / 14399712001440000

def lcRKTree : GridProof :=
  (.sy (.sx .pos (.sz .pos .pos)) (.sx (.sx .pos .pos) .pos))

theorem lcRKGrid : gridCheck (2^256) lcRKData ⟨1,0,1⟩ unitSpan unitSpan
    lcRKTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcRKPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcRK d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcRKGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 14399712001440000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def lcFMData : List BoxTerm :=
  [(-24010000000000, 6, 8, 0),
   (-288117118800000, 6, 4, 2),
   (192078079200000, 6, 4, 1),
   (-48019519800000, 6, 4, 0),
   (-864342712886436, 6, 0, 4),
   (1152456950515248, 6, 0, 3),
   (-672266554467228, 6, 0, 2),
   (192076158419208, 6, 0, 1),
   (-24009519802401, 6, 0, 0),
   (576234237600000, 5, 4, 2),
   (-1015269847200000, 5, 4, 1),
   (274397256000000, 5, 4, 0),
   (3457370851545744, 5, 0, 4),
   (-3614136355875024, 5, 0, 3),
   (-3041920313292672, 5, 0, 2),
   (5538899396852136, 5, 0, 1),
   (-1997214951250764, 5, 0, 0),
   (823200000000000, 4, 5, 0),
   (-288117118800000, 4, 4, 2),
   (823191768000000, 4, 4, 1),
   (-1070154649200000, 4, 4, 0),
   (4939150608000000, 4, 1, 2),
   (-3292767072000000, 4, 1, 1),
   (823191768000000, 4, 1, 0),
   (-5186056277318616, 4, 0, 4),
   (3927667364533584, 4, 0, 3),
   (15119642204065980, 4, 0, 2),
   (-23390935669104192, 4, 0, 1),
   (9076924788644412, 4, 0, 0),
   (-1385717118800000, 3, 4, 0),
   (-9878301216000000, 3, 1, 2),
   (17404625952000000, 3, 1, 1),
   (-4703952960000000, 3, 1, 0),
   (3457370851545744, 3, 0, 4),
   (-1622753463503088, 3, 0, 3),
   (-21717224322385032, 3, 0, 2),
   (28154255169832848, 3, 0, 1),
   (-11752573425890472, 3, 0, 0),
   (-1434715060800000, 2, 3, 0),
   (13439929440000000, 2, 2, 0),
   (4939150608000000, 2, 1, 2),
   (-14111858880000000, 2, 1, 1),
   (-8299200000000000, 2, 1, 0),
   (-864342712886436, 2, 0, 4),
   (156765504329280, 2, 0, 3),
   (13604536058078952, 2, 0, 2),
   (-19902200976000000, 2, 0, 1),
   (13590160732366204, 2, 0, 0),
   (-4939150608000000, 1, 1, 0),
   (-3292767072000000, 1, 0, 2),
   (9407905920000000, 1, 0, 1),
   (-2904690952800000, 1, 0, 0),
   (1646383536000000, 0, 0, 0)]

def lcFM (d h k : ℝ) :=
  boxEval lcFMData (boxPowers d) (boxPowers h) (boxPowers k) / 14400000000000000

def lcFMTree : GridProof :=
  .pos

theorem lcFMGrid : gridCheck (2^256) lcFMData ⟨1,0,1⟩ unitSpan unitSpan
    lcFMTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcFMPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcFM d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcFMGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 14400000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def lcFKData : List BoxTerm :=
  [(-24010000000000, 6, 8, 0),
   (-48019519800000, 6, 4, 4),
   (-24009519802401, 6, 0, 8),
   (823191768000000, 5, 4, 1),
   (-548794512000000, 5, 4, 0),
   (823183536082320, 5, 0, 5),
   (-1385697773683692, 5, 0, 4),
   (-1434700713649392, 5, 0, 3),
   (823200000000000, 4, 5, 0),
   (-1070154649200000, 4, 4, 0),
   (823191768000000, 4, 1, 4),
   (-1070143947653508, 4, 0, 4),
   (13439865600000000, 4, 0, 2),
   (-4939195295553120, 4, 0, 1),
   (1646398431851040, 4, 0, 0),
   (-1385717118800000, 3, 4, 0),
   (-14111858880000000, 3, 1, 1),
   (9407905920000000, 3, 1, 0),
   (-548794512000000, 3, 0, 4),
   (-8299117008000000, 3, 0, 1),
   (-2904661905890472, 3, 0, 0),
   (-1434715060800000, 2, 3, 0),
   (13439929440000000, 2, 2, 0),
   (-8299200000000000, 2, 1, 0),
   (9407905920000000, 2, 0, 1),
   (4182254812366204, 2, 0, 0),
   (-4939150608000000, 1, 1, 0),
   (-2904690952800000, 1, 0, 0),
   (1646383536000000, 0, 0, 0)]

def lcFK (d h k : ℝ) :=
  boxEval lcFKData (boxPowers d) (boxPowers h) (boxPowers k) / 14400000000000000

def lcFKTree : GridProof :=
  (.sy (.sx .pos (.sz .pos .pos)) (.sx (.sx .pos .pos) .pos))

theorem lcFKGrid : gridCheck (2^256) lcFKData ⟨1,0,1⟩ unitSpan unitSpan
    lcFKTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcFKPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcFK d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcFKGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 14400000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def lcFLData : List BoxTerm :=
  [(-153837509765625, 4, 8, 0),
   (-5278717212300000, 3, 4, 0),
   (12502350000000000, 2, 5, 0),
   (-10835370000000000, 2, 4, 0),
   (50050512328271616, 2, 0, 0),
   (-22226400000000000, 1, 4, 0),
   (214500254976000000, 1, 1, 0),
   (-185900220979200000, 1, 0, 0),
   (-25401600000000000, 0, 3, 0),
   (229824000000000000, 0, 2, 0),
   (-398361600000000000, 0, 1, 0),
   (194300345344000000, 0, 0, 0)]

def lcFL (d h k : ℝ) :=
  boxEval lcFLData (boxPowers d) (boxPowers h) (boxPowers k) / 921600000000000000

def lcFLTree : GridProof :=
  .pos

theorem lcFLGrid : gridCheck (2^256) lcFLData ⟨1,0,1⟩ unitSpan unitSpan
    lcFLTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcFLPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcFL d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcFLGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 921600000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def lcFHData : List BoxTerm :=
  [(-23447265625, 3, 8, 0),
   (-562734375000, 3, 7, 0),
   (-5908710937500, 3, 6, 0),
   (-35452265625000, 3, 5, 0),
   (-132945996093750, 3, 4, 0),
   (-319070390625000, 3, 3, 0),
   (-478605585937500, 3, 2, 0),
   (-410233359375000, 3, 1, 0),
   (-153837509765625, 3, 0, 0),
   (-65169348300000, 2, 4, 0),
   (-782032179600000, 2, 3, 0),
   (-3519144808200000, 2, 2, 0),
   (-7038289616400000, 2, 1, 0),
   (-5278717212300000, 2, 0, 0),
   (51450000000000, 1, 5, 0),
   (637980000000000, 1, 4, 0),
   (3025260000000000, 1, 3, 0),
   (6667920000000000, 1, 2, 0),
   (6390090000000000, 1, 1, 0),
   (51717492328271616, 1, 0, 0),
   (-274400000000000, 0, 4, 0),
   (-3292800000000000, 0, 3, 0),
   (-14817600000000000, 0, 2, 0),
   (41864884992000000, 0, 1, 0),
   (6373633996800000, 0, 0, 0)]

def lcFH (d h k : ℝ) :=
  boxEval lcFHData (boxPowers d) (boxPowers h) (boxPowers k) / 921600000000000000

def lcFHTree : GridProof :=
  .pos

theorem lcFHGrid : gridCheck (2^256) lcFHData ⟨1,0,1⟩ unitSpan unitSpan
    lcFHTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem lcFHPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < lcFH d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) lcFHGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 921600000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

#print axioms lcRAData
#print axioms lcRA
#print axioms lcRATree
#print axioms lcRAGrid
#print axioms lcRAPos1
#print axioms lcRMData
#print axioms lcRM
#print axioms lcRMTree
#print axioms lcRMGrid
#print axioms lcRMPos1
#print axioms lcRKData
#print axioms lcRK
#print axioms lcRKTree
#print axioms lcRKGrid
#print axioms lcRKPos1
#print axioms lcFMData
#print axioms lcFM
#print axioms lcFMTree
#print axioms lcFMGrid
#print axioms lcFMPos1
#print axioms lcFKData
#print axioms lcFK
#print axioms lcFKTree
#print axioms lcFKGrid
#print axioms lcFKPos1
#print axioms lcFLData
#print axioms lcFL
#print axioms lcFLTree
#print axioms lcFLGrid
#print axioms lcFLPos1
#print axioms lcFHData
#print axioms lcFH
#print axioms lcFHTree
#print axioms lcFHGrid
#print axioms lcFHPos1

end
end MaisO51
