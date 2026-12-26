import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win3p0Data : List BoxTerm :=
  [(-1740750390625000000000000000000000000000000000000000000, 6, 8, 0),
   (-3133350703125000000000000000000000000000000000000000000, 6, 4, 4),
   (-1410007816406250000000000000000000000000000000000000000, 6, 0, 8),
   (94000521093750000000000000000000000000000000000000000000, 5, 4, 1),
   (-62667014062500000000000000000000000000000000000000000000, 5, 4, 0),
   (84600468984375000000000000000000000000000000000000000000, 5, 0, 5),
   (-137005759494140625000000000000000000000000000000000000000, 5, 0, 4),
   (-483632681027343750000000000000000000000000000000000000000, 5, 0, 3),
   (104445023437500000000000000000000000000000000000000000000, 4, 5, 0),
   (-158756435625000000000000000000000000000000000000000000000, 4, 4, 0),
   (94000521093750000000000000000000000000000000000000000000, 4, 1, 4),
   (-142880792062500000000000000000000000000000000000000000000, 4, 0, 4),
   (4776401478076171875000000000000000000000000000000000000000, 4, 0, 2),
   (-726154025449218750000000000000000000000000000000000000000, 4, 0, 1),
   (242051341816406250000000000000000000000000000000000000000, 4, 0, 0),
   (-159191623222656250000000000000000000000000000000000000000, 3, 4, 0),
   (-2820015632812500000000000000000000000000000000000000000000, 3, 1, 1),
   (1880010421875000000000000000000000000000000000000000000000, 3, 1, 0),
   (-62667014062500000000000000000000000000000000000000000000, 3, 0, 4),
   (-5386229858671875000000000000000000000000000000000000000000, 3, 0, 1),
   (-923085117140625000000000000000000000000000000000000000000, 3, 0, 0),
   (-537369645585937500000000000000000000000000000000000000000, 2, 3, 0),
   (5150445218261718750000000000000000000000000000000000000000, 2, 2, 0),
   (-5984699842968750000000000000000000000000000000000000000000, 2, 1, 0),
   (1880010421875000000000000000000000000000000000000000000000, 2, 0, 1),
   (4813696572661962573076294698287750033194684405416746565361, 2, 0, 0),
   (-597947759179687500000000000000000000000000000000000000000, 1, 1, 0),
   (-1025650130156250000000000000000000000000000000000000000000, 1, 0, 0),
   (199315919726562500000000000000000000000000000000000000000, 0, 0, 0)]

def win3p0 (d h k : ℝ) :=
  boxEval win3p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 9791720947265625000000000000000000000000000000000000000000

def win3p0Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy .pos (.sz .pos (.sx (.sy .pos .pos) (.sy (.sz (.sx .pos (.sy .pos .pos)) (.sx (.sz (.sy .pos (.sx .pos (.sy .pos (.sy (.sz .pos (.sx (.sz .pos .keep) (.sz .pos .keep))) (.sz .pos (.sx (.sx .pos (.sz .pos .keep)) (.sx (.sz .pos .keep) (.sz .pos .keep)))))))) (.sx (.sy .pos (.sz (.sy .pos (.sy .pos .pos)) (.sy .pos .pos))) (.sy .pos (.sy .pos (.sx (.sz .keep .pos) (.sy (.sz .keep .pos) (.sz .keep .pos))))))) (.sz (.sy .pos (.sz (.sy .pos (.sx .pos .pos)) (.sy .pos (.sy .pos .pos)))) .pos))) (.sz .pos (.sx (.sz (.sx .pos .pos) (.sx (.sz .pos .pos) (.sz (.sx .pos .pos) .pos))) (.sz .pos .pos))))))))))

theorem win3p0Grid : gridCheck (2^384) win3p0Data ⟨52,56,64⟩ ⟨54,56,64⟩ ⟨59,62,64⟩
    win3p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win3p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win3p0 d h k ∨ rayInside (Icc (52/64:ℝ) (56/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win3p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 9791720947265625000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win3p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (2111/2500) (4319/5000) (9381/10000) (343/2000) = win3p0 d h k := by
  norm_num [win3p0,win3p0Data,boxEval,boxPowers,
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

def win3p1Data : List BoxTerm :=
  [(-1740750390625000000000000000000000000000000000000000000, 6, 8, 0),
   (-3133350703125000000000000000000000000000000000000000000, 6, 4, 4),
   (-1410007816406250000000000000000000000000000000000000000, 6, 0, 8),
   (94000521093750000000000000000000000000000000000000000000, 5, 4, 1),
   (-62667014062500000000000000000000000000000000000000000000, 5, 4, 0),
   (84600468984375000000000000000000000000000000000000000000, 5, 0, 5),
   (-137475762099609375000000000000000000000000000000000000000, 5, 0, 4),
   (-486452696660156250000000000000000000000000000000000000000, 5, 0, 3),
   (104445023437500000000000000000000000000000000000000000000, 4, 5, 0),
   (-158756435625000000000000000000000000000000000000000000000, 4, 4, 0),
   (94000521093750000000000000000000000000000000000000000000, 4, 1, 4),
   (-142880792062500000000000000000000000000000000000000000000, 4, 0, 4),
   (4811651673486328125000000000000000000000000000000000000000, 4, 0, 2),
   (-740254103613281250000000000000000000000000000000000000000, 4, 0, 1),
   (246751367871093750000000000000000000000000000000000000000, 4, 0, 0),
   (-159713848339843750000000000000000000000000000000000000000, 3, 4, 0),
   (-2820015632812500000000000000000000000000000000000000000000, 3, 1, 1),
   (1880010421875000000000000000000000000000000000000000000000, 3, 1, 0),
   (-62667014062500000000000000000000000000000000000000000000, 3, 0, 4),
   (-5442630171328125000000000000000000000000000000000000000000, 3, 0, 1),
   (-911805054609375000000000000000000000000000000000000000000, 3, 0, 0),
   (-540502996289062500000000000000000000000000000000000000000, 2, 3, 0),
   (5189612102050781250000000000000000000000000000000000000000, 2, 2, 0),
   (-6047366857031250000000000000000000000000000000000000000000, 2, 1, 0),
   (1880010421875000000000000000000000000000000000000000000000, 2, 0, 1),
   (4855462388193611137899485384296135676119684405416746565361, 2, 0, 0),
   (-613614512695312500000000000000000000000000000000000000000, 1, 1, 0),
   (-1013116727343750000000000000000000000000000000000000000000, 1, 0, 0),
   (204538170898437500000000000000000000000000000000000000000, 0, 0, 0)]

def win3p1 (d h k : ℝ) :=
  boxEval win3p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 9791720947265625000000000000000000000000000000000000000000

def win3p1Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy .pos (.sz .pos (.sx (.sy .pos .pos) (.sy (.sz (.sx .pos (.sy .pos .pos)) (.sx (.sz (.sy .pos (.sx .pos (.sy .pos (.sy (.sz .pos (.sx (.sz .pos .keep) (.sz .pos .keep))) (.sz .pos (.sx (.sx .pos (.sz .pos .keep)) (.sx (.sz .pos .keep) (.sz .pos .keep)))))))) (.sx (.sy .pos (.sz (.sy .pos (.sy .pos .pos)) (.sy .pos .pos))) (.sy .pos (.sy .pos (.sx (.sz .keep .pos) (.sy (.sz .keep .pos) (.sz .keep .pos))))))) (.sz (.sy .pos (.sz (.sy .pos (.sx .pos .pos)) (.sy .pos (.sy .pos .pos)))) .pos))) (.sz .pos (.sx (.sz (.sx .pos .pos) (.sx (.sz .pos .pos) (.sz (.sx .pos .pos) .pos))) (.sz .pos .pos))))))))))

theorem win3p1Grid : gridCheck (2^384) win3p1Data ⟨52,56,64⟩ ⟨54,56,64⟩ ⟨59,62,64⟩
    win3p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win3p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win3p1 d h k ∨ rayInside (Icc (52/64:ℝ) (56/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win3p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 9791720947265625000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win3p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (2111/2500) (4319/5000) (9381/10000) (69/400) = win3p1 d h k := by
  norm_num [win3p1,win3p1Data,boxEval,boxPowers,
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

theorem win3_proof {m : ℝ} (hm : m ∈ Icc (343/2000:ℝ) (69/400)) :
    rayWindow m (Icc (52/64:ℝ) (56/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (62/64)) := by
  apply ray_window_at hm (show rayTrialBox (2111/2500) (4319/5000) (9381/10000) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win3p0_eq hd]
    exact win3p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win3p1_eq hd]
    exact win3p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win3p0Data
#print axioms win3p0
#print axioms win3p0Tree
#print axioms win3p0Grid
#print axioms win3p0Pos1
#print axioms win3p0_eq
#print axioms win3p1Data
#print axioms win3p1
#print axioms win3p1Tree
#print axioms win3p1Grid
#print axioms win3p1Pos1
#print axioms win3p1_eq
#print axioms win3_proof

end
end MaisO51
