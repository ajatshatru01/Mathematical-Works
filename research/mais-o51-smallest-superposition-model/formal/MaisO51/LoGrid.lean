import MaisO51.GridCheck
import MaisO51.CoTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

def loBackAData : List BoxTerm :=
  [(-10125000000000000000000, 6, 8, 0),
   (-315000000000000000000000, 5, 4, 0),
   (607500000000000000000000, 4, 5, 0),
   (-486000000000000000000000, 4, 4, 0),
   (945000000000000000000000, 4, 0, 0),
   (-841500000000000000000000, 3, 4, 0),
   (9450000000000000000000000, 3, 1, 0),
   (-7560000000000000000000000, 3, 0, 0),
   (-2619000000000000000000000, 2, 3, 0),
   (23625000000000000000000000, 2, 2, 0),
   (-37800000000000000000000000, 2, 1, 0),
   (17228342823203434723727567, 2, 0, 0),
   (-945000000000000000000000, 1, 1, 0),
   (756000000000000000000000, 1, 0, 0),
   (315000000000000000000000, 0, 0, 0)]

def loBackA (d h k : ℝ) :=
  boxEval loBackAData (boxPowers d) (boxPowers h) (boxPowers k) / 56953125000000000000000000

def loBackATree : GridProof :=
  .pos

theorem loBackAGrid : gridCheck (2^384) loBackAData ⟨1,0,1⟩ unitSpan unitSpan
    loBackATree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem loBackAPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < loBackA d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) loBackAGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 56953125000000000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def loBackMData : List BoxTerm :=
  [(-10125000000000000000000, 6, 8, 0),
   (-135000000000000000000000, 6, 4, 2),
   (90000000000000000000000, 6, 4, 1),
   (-22500000000000000000000, 6, 4, 0),
   (-450000000000000000000000, 6, 0, 4),
   (600000000000000000000000, 6, 0, 3),
   (-350000000000000000000000, 6, 0, 2),
   (100000000000000000000000, 6, 0, 1),
   (-12500000000000000000000, 6, 0, 0),
   (270000000000000000000000, 5, 4, 2),
   (-765000000000000000000000, 5, 4, 1),
   (225000000000000000000000, 5, 4, 0),
   (1800000000000000000000000, 5, 0, 4),
   (50000000000000000000000, 5, 0, 3),
   (-10040000000000000000000000, 5, 0, 2),
   (12120000000000000000000000, 5, 0, 1),
   (-4195000000000000000000000, 5, 0, 0),
   (607500000000000000000000, 4, 5, 0),
   (-135000000000000000000000, 4, 4, 2),
   (675000000000000000000000, 4, 4, 1),
   (-1026000000000000000000000, 4, 4, 0),
   (4050000000000000000000000, 4, 1, 2),
   (-2700000000000000000000000, 4, 1, 1),
   (675000000000000000000000, 4, 1, 0),
   (-2700000000000000000000000, 4, 0, 4),
   (-3750000000000000000000000, 4, 0, 3),
   (50665000000000000000000000, 4, 0, 2),
   (-76360000000000000000000000, 4, 0, 1),
   (32535000000000000000000000, 4, 0, 0),
   (-976500000000000000000000, 3, 4, 0),
   (-8100000000000000000000000, 3, 1, 2),
   (22950000000000000000000000, 3, 1, 1),
   (-6750000000000000000000000, 3, 1, 0),
   (1800000000000000000000000, 3, 0, 4),
   (4950000000000000000000000, 3, 0, 3),
   (-72510000000000000000000000, 3, 0, 2),
   (107940000000000000000000000, 3, 0, 1),
   (-50010000000000000000000000, 3, 0, 0),
   (-3429000000000000000000000, 2, 3, 0),
   (33750000000000000000000000, 2, 2, 0),
   (4050000000000000000000000, 2, 1, 2),
   (-20250000000000000000000000, 2, 1, 1),
   (-37800000000000000000000000, 2, 1, 0),
   (-450000000000000000000000, 2, 0, 4),
   (-1850000000000000000000000, 2, 0, 3),
   (34935000000000000000000000, 2, 0, 2),
   (-57300000000000000000000000, 2, 0, 1),
   (47428861222132332060962897, 2, 0, 0),
   (-4995000000000000000000000, 1, 1, 0),
   (-2700000000000000000000000, 1, 0, 2),
   (13500000000000000000000000, 1, 0, 1),
   (-6804000000000000000000000, 1, 0, 0),
   (1665000000000000000000000, 0, 0, 0)]

def loBackM (d h k : ℝ) :=
  boxEval loBackMData (boxPowers d) (boxPowers h) (boxPowers k) / 56953125000000000000000000

def loBackMTree : GridProof :=
  (.sx .pos (.sy .pos .pos))

theorem loBackMGrid : gridCheck (2^384) loBackMData ⟨1,0,1⟩ unitSpan unitSpan
    loBackMTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem loBackMPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < loBackM d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) loBackMGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 56953125000000000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def loBackKData : List BoxTerm :=
  [(-10125000000000000000000, 6, 8, 0),
   (-22500000000000000000000, 6, 4, 4),
   (-12500000000000000000000, 6, 0, 8),
   (675000000000000000000000, 5, 4, 1),
   (-450000000000000000000000, 5, 4, 0),
   (750000000000000000000000, 5, 0, 5),
   (-1135000000000000000000000, 5, 0, 4),
   (-3810000000000000000000000, 5, 0, 3),
   (607500000000000000000000, 4, 5, 0),
   (-1026000000000000000000000, 4, 4, 0),
   (675000000000000000000000, 4, 1, 4),
   (-1140000000000000000000000, 4, 0, 4),
   (36375000000000000000000000, 4, 0, 2),
   (-4050000000000000000000000, 4, 0, 1),
   (1350000000000000000000000, 4, 0, 0),
   (-976500000000000000000000, 3, 4, 0),
   (-20250000000000000000000000, 3, 1, 1),
   (13500000000000000000000000, 3, 1, 0),
   (-450000000000000000000000, 3, 0, 4),
   (-42000000000000000000000000, 3, 0, 1),
   (-7560000000000000000000000, 3, 0, 0),
   (-3429000000000000000000000, 2, 3, 0),
   (33750000000000000000000000, 2, 2, 0),
   (-37800000000000000000000000, 2, 1, 0),
   (13500000000000000000000000, 2, 0, 1),
   (33928861222132332060962897, 2, 0, 0),
   (-4995000000000000000000000, 1, 1, 0),
   (-6804000000000000000000000, 1, 0, 0),
   (1665000000000000000000000, 0, 0, 0)]

def loBackK (d h k : ℝ) :=
  boxEval loBackKData (boxPowers d) (boxPowers h) (boxPowers k) / 56953125000000000000000000

def loBackKTree : GridProof :=
  (.sz (.sx .pos .pos) (.sy .pos (.sy (.sz .pos .pos) (.sy (.sz (.sx .pos .pos) (.sx .pos .pos)) (.sx .pos (.sz .pos .pos))))))

theorem loBackKGrid : gridCheck (2^384) loBackKData ⟨1,0,1⟩ unitSpan unitSpan
    loBackKTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem loBackKPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < loBackK d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) loBackKGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 56953125000000000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def loFrontAData : List BoxTerm :=
  [(-125000000000000000000, 4, 8, 0),
   (-3150000000000000000000, 3, 4, 0),
   (7500000000000000000000, 2, 5, 0),
   (-6000000000000000000000, 2, 4, 0),
   (11655000000000000000000, 2, 0, 0),
   (-10000000000000000000000, 1, 4, 0),
   (94500000000000000000000, 1, 1, 0),
   (-75600000000000000000000, 1, 0, 0),
   (-30000000000000000000000, 0, 3, 0),
   (262500000000000000000000, 0, 2, 0),
   (-420000000000000000000000, 0, 1, 0),
   (191683946630963244574511, 0, 0, 0)]

def loFrontA (d h k : ℝ) :=
  boxEval loFrontAData (boxPowers d) (boxPowers h) (boxPowers k) / 703125000000000000000000

def loFrontATree : GridProof :=
  .pos

theorem loFrontAGrid : gridCheck (2^384) loFrontAData ⟨1,0,1⟩ unitSpan unitSpan
    loFrontATree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem loFrontAPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < loFrontA d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) loFrontAGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 703125000000000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def loFrontMData : List BoxTerm :=
  [(-12500000000000000000000, 6, 8, 0),
   (-135000000000000000000000, 6, 4, 2),
   (90000000000000000000000, 6, 4, 1),
   (-22500000000000000000000, 6, 4, 0),
   (-364500000000000000000000, 6, 0, 4),
   (486000000000000000000000, 6, 0, 3),
   (-283500000000000000000000, 6, 0, 2),
   (81000000000000000000000, 6, 0, 1),
   (-10125000000000000000000, 6, 0, 0),
   (270000000000000000000000, 5, 4, 2),
   (-765000000000000000000000, 5, 4, 1),
   (225000000000000000000000, 5, 4, 0),
   (1458000000000000000000000, 5, 0, 4),
   (612000000000000000000000, 5, 0, 3),
   (-9504000000000000000000000, 5, 0, 2),
   (11074500000000000000000000, 5, 0, 1),
   (-3798000000000000000000000, 5, 0, 0),
   (750000000000000000000000, 4, 5, 0),
   (-135000000000000000000000, 4, 4, 2),
   (675000000000000000000000, 4, 4, 1),
   (-1140000000000000000000000, 4, 4, 0),
   (4050000000000000000000000, 4, 1, 2),
   (-2700000000000000000000000, 4, 1, 1),
   (675000000000000000000000, 4, 1, 0),
   (-2187000000000000000000000, 4, 0, 4),
   (-4752000000000000000000000, 4, 0, 3),
   (47452500000000000000000000, 4, 0, 2),
   (-69556500000000000000000000, 4, 0, 1),
   (29394000000000000000000000, 4, 0, 0),
   (-1135000000000000000000000, 3, 4, 0),
   (-8100000000000000000000000, 3, 1, 2),
   (22950000000000000000000000, 3, 1, 1),
   (-6750000000000000000000000, 3, 1, 0),
   (1458000000000000000000000, 3, 0, 4),
   (5724000000000000000000000, 3, 0, 3),
   (-67959000000000000000000000, 3, 0, 2),
   (98001000000000000000000000, 3, 0, 1),
   (-45054000000000000000000000, 3, 0, 0),
   (-3810000000000000000000000, 2, 3, 0),
   (36375000000000000000000000, 2, 2, 0),
   (4050000000000000000000000, 2, 1, 2),
   (-20250000000000000000000000, 2, 1, 1),
   (-42000000000000000000000000, 2, 1, 0),
   (-364500000000000000000000, 2, 0, 4),
   (-2070000000000000000000000, 2, 0, 3),
   (32994000000000000000000000, 2, 0, 2),
   (-53100000000000000000000000, 2, 0, 1),
   (47428861222132332060962897, 2, 0, 0),
   (-4050000000000000000000000, 1, 1, 0),
   (-2700000000000000000000000, 1, 0, 2),
   (13500000000000000000000000, 1, 0, 1),
   (-7560000000000000000000000, 1, 0, 0),
   (1350000000000000000000000, 0, 0, 0)]

def loFrontM (d h k : ℝ) :=
  boxEval loFrontMData (boxPowers d) (boxPowers h) (boxPowers k) / 70312500000000000000000000

def loFrontMTree : GridProof :=
  (.sx (.sy .pos (.sy .pos .pos)) (.sy .pos (.sy .pos (.sx (.sy (.sz (.sx .pos (.sy .pos (.sx .pos .pos))) .pos) (.sz (.sx .pos (.sz .pos .pos)) .pos)) (.sy (.sy .pos .pos) .pos)))))

theorem loFrontMGrid : gridCheck (2^384) loFrontMData ⟨1,0,1⟩ unitSpan unitSpan
    loFrontMTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem loFrontMPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < loFrontM d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) loFrontMGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 70312500000000000000000000)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def loCommonData : List BoxTerm :=
  [(-12500000000000000000000, 6, 8, 0),
   (-22500000000000000000000, 6, 4, 4),
   (-10125000000000000000000, 6, 0, 8),
   (675000000000000000000000, 5, 4, 1),
   (-450000000000000000000000, 5, 4, 0),
   (607500000000000000000000, 5, 0, 5),
   (-976500000000000000000000, 5, 0, 4),
   (-3429000000000000000000000, 5, 0, 3),
   (750000000000000000000000, 4, 5, 0),
   (-1140000000000000000000000, 4, 4, 0),
   (675000000000000000000000, 4, 1, 4),
   (-1026000000000000000000000, 4, 0, 4),
   (33750000000000000000000000, 4, 0, 2),
   (-4995000000000000000000000, 4, 0, 1),
   (1665000000000000000000000, 4, 0, 0),
   (-1135000000000000000000000, 3, 4, 0),
   (-20250000000000000000000000, 3, 1, 1),
   (13500000000000000000000000, 3, 1, 0),
   (-450000000000000000000000, 3, 0, 4),
   (-37800000000000000000000000, 3, 0, 1),
   (-6804000000000000000000000, 3, 0, 0),
   (-3810000000000000000000000, 2, 3, 0),
   (36375000000000000000000000, 2, 2, 0),
   (-42000000000000000000000000, 2, 1, 0),
   (13500000000000000000000000, 2, 0, 1),
   (33928861222132332060962897, 2, 0, 0),
   (-4050000000000000000000000, 1, 1, 0),
   (-7560000000000000000000000, 1, 0, 0),
   (1350000000000000000000000, 0, 0, 0)]

def loCommon (d h k : ℝ) :=
  boxEval loCommonData (boxPowers d) (boxPowers h) (boxPowers k) / 70312500000000000000000000

def loCommonTree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy (.sz .pos (.sy .pos (.sz .pos (.sy .pos (.sy .pos .pos))))) (.sz .pos .pos)) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos .pos))) (.sy .pos (.sx (.sy .pos (.sz (.sx (.sy (.sz .pos (.sx .pos (.sz .pos (.sz .pos (.sx .pos .pos))))) (.sy (.sz .pos (.sx .pos (.sz .pos (.sx .pos .keep)))) .pos)) (.sy (.sz .pos (.sx (.sz (.sx .pos .pos) (.sz (.sx .pos .pos) .pos)) .pos)) (.sz .pos (.sz (.sx .pos .pos) (.sx (.sy (.sz (.sx .keep .pos) (.sy (.sy (.sx .keep .pos) .pos) .pos)) .pos) .pos))))) (.sx (.sy (.sx .pos (.sx .pos .pos)) (.sx (.sz .pos .pos) (.sz (.sy (.sx (.sz .pos .pos) (.sy (.sz .keep .pos) .pos)) .pos) .pos))) (.sy .pos .pos)))) (.sy .pos .pos)))) (.sy .pos .pos))) (.sz .pos (.sx (.sz .pos (.sx .pos .pos)) .pos)))))))))

theorem loCommonGrid : gridCheck (2^384) loCommonData ⟨770,790,1000⟩ ⟨850,870,1000⟩ ⟨955,980,1000⟩
    loCommonTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem loCommonPos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < loCommon d h k ∨ coBox d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) loCommonGrid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 70312500000000000000000000)
  · right
    simpa only [inTarget,coBox,Nat.cast_ofNat] using h1

#print axioms loBackAData
#print axioms loBackA
#print axioms loBackATree
#print axioms loBackAGrid
#print axioms loBackAPos1
#print axioms loBackMData
#print axioms loBackM
#print axioms loBackMTree
#print axioms loBackMGrid
#print axioms loBackMPos1
#print axioms loBackKData
#print axioms loBackK
#print axioms loBackKTree
#print axioms loBackKGrid
#print axioms loBackKPos1
#print axioms loFrontAData
#print axioms loFrontA
#print axioms loFrontATree
#print axioms loFrontAGrid
#print axioms loFrontAPos1
#print axioms loFrontMData
#print axioms loFrontM
#print axioms loFrontMTree
#print axioms loFrontMGrid
#print axioms loFrontMPos1
#print axioms loCommonData
#print axioms loCommon
#print axioms loCommonTree
#print axioms loCommonGrid
#print axioms loCommonPos1

end
end MaisO51
