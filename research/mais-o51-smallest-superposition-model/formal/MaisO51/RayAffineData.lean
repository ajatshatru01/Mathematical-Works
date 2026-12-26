import MaisO51.GridCheck

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def raFBaseData : List BoxTerm :=
  [(-100, 4, 8, 0),
   (-2520, 3, 4, 0),
   (6000, 2, 5, 0),
   (-4800, 2, 4, 0),
   (9324, 2, 0, 0),
   (-8000, 1, 4, 0),
   (75600, 1, 1, 0),
   (-60480, 1, 0, 0),
   (-24000, 0, 3, 0),
   (210000, 0, 2, 0),
   (-336000, 0, 1, 0),
   (151075, 0, 0, 0)]

def raFBase (d h k : ℝ) :=
  boxEval raFBaseData (boxPowers d) (boxPowers h) (boxPowers k) / 562500

def raFBaseTree : GridProof :=
  (.sy .pos .pos)

theorem raFBaseGrid : gridCheck (2^192) raFBaseData ⟨1,0,1⟩ unitSpan unitSpan
    raFBaseTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem raFBasePos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < raFBase d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) raFBaseGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 562500)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def raFSlopeData : List BoxTerm :=
  [(126, 4, 0, 0),
   (-20, 3, 4, 0),
   (-120, 2, 3, 0),
   (1500, 2, 2, 0),
   (-2400, 2, 1, 0),
   (851, 2, 0, 0),
   (-600, 1, 1, 0),
   (480, 1, 0, 0),
   (200, 0, 0, 0)]

def raFSlope (d h k : ℝ) :=
  boxEval raFSlopeData (boxPowers d) (boxPowers h) (boxPowers k) / 375

def raFSlopeTree : GridProof :=
  .pos

theorem raFSlopeGrid : gridCheck (2^192) raFSlopeData ⟨1,0,1⟩ unitSpan unitSpan
    raFSlopeTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem raFSlopePos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < raFSlope d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) raFSlopeGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 375)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def raRBaseData : List BoxTerm :=
  [(-324, 6, 8, 0),
   (-10080, 5, 4, 0),
   (19440, 4, 5, 0),
   (-15552, 4, 4, 0),
   (30240, 4, 0, 0),
   (-26928, 3, 4, 0),
   (302400, 3, 1, 0),
   (-241920, 3, 0, 0),
   (-83808, 2, 3, 0),
   (756000, 2, 2, 0),
   (-1209600, 2, 1, 0),
   (533611, 2, 0, 0),
   (-30240, 1, 1, 0),
   (24192, 1, 0, 0),
   (10080, 0, 0, 0)]

def raRBase (d h k : ℝ) :=
  boxEval raRBaseData (boxPowers d) (boxPowers h) (boxPowers k) / 1822500

def raRBaseTree : GridProof :=
  .pos

theorem raRBaseGrid : gridCheck (2^192) raRBaseData ⟨1,0,1⟩ unitSpan unitSpan
    raRBaseTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem raRBasePos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < raRBase d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) raRBaseGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 1822500)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

def raRSlopeData : List BoxTerm :=
  [(560, 4, 0, 0),
   (-72, 3, 4, 0),
   (-432, 2, 3, 0),
   (5400, 2, 2, 0),
   (-8640, 2, 1, 0),
   (3305, 2, 0, 0),
   (-2160, 1, 1, 0),
   (1728, 1, 0, 0),
   (720, 0, 0, 0)]

def raRSlope (d h k : ℝ) :=
  boxEval raRSlopeData (boxPowers d) (boxPowers h) (boxPowers k) / 1215

def raRSlopeTree : GridProof :=
  .pos

theorem raRSlopeGrid : gridCheck (2^192) raRSlopeData ⟨1,0,1⟩ unitSpan unitSpan
    raRSlopeTree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem raRSlopePos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < raRSlope d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) raRSlopeGrid with h1|h1
  · exact div_pos h1 (by norm_num : (0:ℝ) < 1215)
  · have e := h1.1
    simp only [inTarget,Set.mem_Icc,Nat.cast_one,Nat.cast_zero,div_one] at e
    linarith [e.1,e.2]

#print axioms raFBaseData
#print axioms raFBase
#print axioms raFBaseTree
#print axioms raFBaseGrid
#print axioms raFBasePos1
#print axioms raFSlopeData
#print axioms raFSlope
#print axioms raFSlopeTree
#print axioms raFSlopeGrid
#print axioms raFSlopePos1
#print axioms raRBaseData
#print axioms raRBase
#print axioms raRBaseTree
#print axioms raRBaseGrid
#print axioms raRBasePos1
#print axioms raRSlopeData
#print axioms raRSlope
#print axioms raRSlopeTree
#print axioms raRSlopeGrid
#print axioms raRSlopePos1

end
end MaisO51
