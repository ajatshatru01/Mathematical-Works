import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win2p0Data : List BoxTerm :=
  [(-1709822500000000000000000000000000000000000000000000, 6, 8, 0),
   (-3077680500000000000000000000000000000000000000000000, 6, 4, 4),
   (-1384956225000000000000000000000000000000000000000000, 6, 0, 8),
   (92330415000000000000000000000000000000000000000000000, 5, 4, 1),
   (-61553610000000000000000000000000000000000000000000000, 5, 4, 0),
   (83097373500000000000000000000000000000000000000000000, 5, 0, 5),
   (-134202258202500000000000000000000000000000000000000000, 5, 0, 4),
   (-472824055215000000000000000000000000000000000000000000, 5, 0, 3),
   (102589350000000000000000000000000000000000000000000000, 4, 5, 0),
   (-155935812000000000000000000000000000000000000000000000, 4, 4, 0),
   (92330415000000000000000000000000000000000000000000000, 4, 1, 4),
   (-140342230800000000000000000000000000000000000000000000, 4, 0, 4),
   (4663840087687500000000000000000000000000000000000000000, 4, 0, 2),
   (-702172806075000000000000000000000000000000000000000000, 4, 0, 1),
   (234057602025000000000000000000000000000000000000000000, 4, 0, 0),
   (-155952910225000000000000000000000000000000000000000000, 3, 4, 0),
   (-2769912450000000000000000000000000000000000000000000000, 3, 1, 1),
   (1846608300000000000000000000000000000000000000000000000, 3, 1, 0),
   (-61553610000000000000000000000000000000000000000000000, 3, 0, 4),
   (-5246214180300000000000000000000000000000000000000000000, 3, 0, 1),
   (-915548395140000000000000000000000000000000000000000000, 3, 0, 0),
   (-525360061350000000000000000000000000000000000000000000, 2, 3, 0),
   (5028160516875000000000000000000000000000000000000000000, 2, 2, 0),
   (-5829126867000000000000000000000000000000000000000000000, 2, 1, 0),
   (1846608300000000000000000000000000000000000000000000000, 2, 0, 1),
   (4695671754973199860539817746652490153756848031539025281, 2, 0, 0),
   (-575013306750000000000000000000000000000000000000000000, 1, 1, 0),
   (-1017275994600000000000000000000000000000000000000000000, 1, 0, 0),
   (191671102250000000000000000000000000000000000000000000, 0, 0, 0)]

def win2p0 (d h k : ℝ) :=
  boxEval win2p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 9617751562500000000000000000000000000000000000000000000

def win2p0Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy .pos .pos) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx .pos (.sy .pos (.sx (.sy (.sz .pos (.sz .pos .keep)) (.sz .pos (.sx .pos (.sz .pos .keep)))) (.sy (.sz .pos (.sz .pos (.sx .keep .pos))) (.sz .pos (.sz .pos (.sx .keep .pos)))))))) (.sx (.sy .pos (.sy .pos (.sz (.sy (.sz (.sx .pos (.sx .pos .keep)) (.sx .pos .pos)) (.sz (.sx .pos (.sx .pos .keep)) (.sx .pos (.sx .pos .keep)))) (.sx .pos (.sy .pos .pos))))) (.sy .pos (.sy .pos (.sy (.sz (.sx .keep .pos) .pos) (.sz (.sx .keep (.sz (.sx .keep .pos) .pos)) .pos)))))) (.sy .pos (.sz (.sy .pos (.sz .pos .pos)) .pos)))) (.sz .pos (.sx (.sz .pos (.sx (.sz .pos .pos) (.sz .pos .pos))) .pos)))))))))

theorem win2p0Grid : gridCheck (2^384) win2p0Data ⟨51,55,64⟩ ⟨54,56,64⟩ ⟨59,62,64⟩
    win2p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win2p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win2p0 d h k ∨ rayInside (Icc (51/64:ℝ) (55/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win2p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 9617751562500000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win2p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (827/1000) (8621/10000) (1181/1250) (1707/10000) = win2p0 d h k := by
  norm_num [win2p0,win2p0Data,boxEval,boxPowers,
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

def win2p1Data : List BoxTerm :=
  [(-1709822500000000000000000000000000000000000000000000, 6, 8, 0),
   (-3077680500000000000000000000000000000000000000000000, 6, 4, 4),
   (-1384956225000000000000000000000000000000000000000000, 6, 0, 8),
   (92330415000000000000000000000000000000000000000000000, 5, 4, 1),
   (-61553610000000000000000000000000000000000000000000000, 5, 4, 0),
   (83097373500000000000000000000000000000000000000000000, 5, 0, 5),
   (-134571579862500000000000000000000000000000000000000000, 5, 0, 4),
   (-475039985175000000000000000000000000000000000000000000, 5, 0, 3),
   (102589350000000000000000000000000000000000000000000000, 4, 5, 0),
   (-155935812000000000000000000000000000000000000000000000, 4, 4, 0),
   (92330415000000000000000000000000000000000000000000000, 4, 1, 4),
   (-140342230800000000000000000000000000000000000000000000, 4, 0, 4),
   (4691539212187500000000000000000000000000000000000000000, 4, 0, 2),
   (-713252455875000000000000000000000000000000000000000000, 4, 0, 1),
   (237750818625000000000000000000000000000000000000000000, 4, 0, 0),
   (-156363267625000000000000000000000000000000000000000000, 3, 4, 0),
   (-2769912450000000000000000000000000000000000000000000000, 3, 1, 1),
   (1846608300000000000000000000000000000000000000000000000, 3, 1, 0),
   (-61553610000000000000000000000000000000000000000000000, 3, 0, 4),
   (-5290532779500000000000000000000000000000000000000000000, 3, 0, 1),
   (-906684675300000000000000000000000000000000000000000000, 3, 0, 0),
   (-527822205750000000000000000000000000000000000000000000, 2, 3, 0),
   (5058937321875000000000000000000000000000000000000000000, 2, 2, 0),
   (-5878369755000000000000000000000000000000000000000000000, 2, 1, 0),
   (1846608300000000000000000000000000000000000000000000000, 2, 0, 1),
   (4728184166981106539759197911342034601756848031539025281, 2, 0, 0),
   (-587324028750000000000000000000000000000000000000000000, 1, 1, 0),
   (-1007427417000000000000000000000000000000000000000000000, 1, 0, 0),
   (195774676250000000000000000000000000000000000000000000, 0, 0, 0)]

def win2p1 (d h k : ℝ) :=
  boxEval win2p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 9617751562500000000000000000000000000000000000000000000

def win2p1Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy .pos .pos) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx .pos (.sy .pos (.sx (.sy (.sz .pos (.sz .pos .keep)) (.sz .pos (.sx .pos (.sz .pos .keep)))) (.sy (.sz .pos (.sz .pos (.sx .keep .pos))) (.sz .pos (.sz .pos (.sx .keep .pos)))))))) (.sx (.sy .pos (.sy .pos (.sz (.sy (.sz (.sx .pos (.sx .pos .keep)) (.sx .pos .pos)) (.sz (.sx .pos (.sx .pos .keep)) (.sx .pos (.sx .pos .keep)))) (.sx .pos (.sy .pos .pos))))) (.sy .pos (.sy .pos (.sy (.sz (.sx .keep .pos) .pos) (.sz (.sx .keep (.sz (.sx .keep .pos) .pos)) .pos)))))) (.sy .pos (.sz (.sy .pos (.sz .pos .pos)) .pos)))) (.sz .pos (.sx (.sz .pos (.sx (.sz .pos .pos) (.sz .pos .pos))) .pos)))))))))

theorem win2p1Grid : gridCheck (2^384) win2p1Data ⟨51,55,64⟩ ⟨54,56,64⟩ ⟨59,62,64⟩
    win2p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win2p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win2p1 d h k ∨ rayInside (Icc (51/64:ℝ) (55/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win2p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 9617751562500000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win2p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (827/1000) (8621/10000) (1181/1250) (343/2000) = win2p1 d h k := by
  norm_num [win2p1,win2p1Data,boxEval,boxPowers,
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

theorem win2_proof {m : ℝ} (hm : m ∈ Icc (1707/10000:ℝ) (343/2000)) :
    rayWindow m (Icc (51/64:ℝ) (55/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) := by
  apply ray_window_at hm (show rayTrialBox (827/1000) (8621/10000) (1181/1250) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win2p0_eq hd]
    exact win2p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win2p1_eq hd]
    exact win2p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win2p0Data
#print axioms win2p0
#print axioms win2p0Tree
#print axioms win2p0Grid
#print axioms win2p0Pos1
#print axioms win2p0_eq
#print axioms win2p1Data
#print axioms win2p1
#print axioms win2p1Tree
#print axioms win2p1Grid
#print axioms win2p1Pos1
#print axioms win2p1_eq
#print axioms win2_proof

end
end MaisO51
