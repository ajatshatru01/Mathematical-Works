import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win9p0Data : List BoxTerm :=
  [(-36587376562500000000000000000000000000000000000000000000, 6, 8, 0),
   (-65857277812500000000000000000000000000000000000000000000, 6, 4, 4),
   (-29635775015625000000000000000000000000000000000000000000, 6, 0, 8),
   (1975718334375000000000000000000000000000000000000000000000, 5, 4, 1),
   (-1317145556250000000000000000000000000000000000000000000000, 5, 4, 0),
   (1778146500937500000000000000000000000000000000000000000000, 5, 0, 5),
   (-3052484826609375000000000000000000000000000000000000000000, 5, 0, 4),
   (-11202322955906250000000000000000000000000000000000000000000, 5, 0, 3),
   (2195242593750000000000000000000000000000000000000000000000, 4, 5, 0),
   (-3336768742500000000000000000000000000000000000000000000000, 4, 4, 0),
   (1975718334375000000000000000000000000000000000000000000000, 4, 1, 4),
   (-3003091868250000000000000000000000000000000000000000000000, 4, 0, 4),
   (113356839434765625000000000000000000000000000000000000000000, 4, 0, 2),
   (-20448684760781250000000000000000000000000000000000000000000, 4, 0, 1),
   (6816228253593750000000000000000000000000000000000000000000, 4, 0, 0),
   (-3537999313593750000000000000000000000000000000000000000000, 3, 4, 0),
   (-59271550031250000000000000000000000000000000000000000000000, 3, 1, 1),
   (39514366687500000000000000000000000000000000000000000000000, 3, 1, 0),
   (-1317145556250000000000000000000000000000000000000000000000, 3, 0, 4),
   (-133953703070625000000000000000000000000000000000000000000000, 3, 0, 1),
   (-15252545541375000000000000000000000000000000000000000000000, 3, 0, 0),
   (-12447025506562500000000000000000000000000000000000000000000, 2, 3, 0),
   (122659179925781250000000000000000000000000000000000000000000, 2, 2, 0),
   (-148837447856250000000000000000000000000000000000000000000000, 2, 1, 0),
   (39514366687500000000000000000000000000000000000000000000000, 2, 0, 1),
   (117232524581288614775648461408791560175488067610810208040649, 2, 0, 0),
   (-18330275657812500000000000000000000000000000000000000000000, 1, 1, 0),
   (-16947272823750000000000000000000000000000000000000000000000, 1, 0, 0),
   (6110091885937500000000000000000000000000000000000000000000, 0, 0, 0)]

def win9p0 (d h k : ℝ) :=
  boxEval win9p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 205803993164062500000000000000000000000000000000000000000000

def win9p0Tree : GridProof :=
  (.sy .pos (.sz .pos (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz .pos .pos)) (.sx .pos (.sz .pos (.sx .pos (.sy (.sz (.sx (.sy .pos (.sy (.sz .pos (.sx .pos .keep)) (.sz .pos (.sx .pos .keep)))) (.sy (.sx (.sz .pos (.sz (.sy .pos .keep) (.sx (.sy .pos .keep) (.sy .pos .keep)))) (.sz (.sx (.sz .pos (.sy .pos .keep)) (.sz .pos (.sy .pos .keep))) (.sz (.sx (.sy .pos .keep) (.sy .pos .keep)) (.sx (.sy .pos .keep) (.sy .pos .keep))))) (.sx (.sz .pos .keep) (.sz (.sx (.sy (.sz .pos .keep) .pos) (.sy (.sz .pos .keep) .pos)) .keep)))) (.sx (.sy (.sz (.sz (.sy .pos (.sx .pos .keep)) (.sy .pos (.sx .pos .keep))) .pos) (.sz (.sy (.sz (.sx .pos .keep) (.sx .pos .keep)) (.sz (.sx .pos .keep) (.sx .pos .keep))) (.sy (.sx .pos .keep) (.sx .pos .keep)))) (.sy (.sx (.sx (.sz (.sz (.sy .pos .keep) (.sy .pos .keep)) .pos) (.sz (.sy .pos .keep) .pos)) (.sz (.sy .pos .keep) .pos)) .keep))) (.sz (.sx .pos (.sx .pos (.sx (.sy (.sy (.sz .pos .keep) .pos) .pos) (.sy (.sy (.sz .pos .keep) .pos) .pos)))) (.sx (.sz (.sx .pos (.sz .pos (.sx .pos (.sy .keep .pos)))) (.sy (.sz (.sy (.sx .pos .keep) .pos) (.sy (.sx .pos .keep) .pos)) .pos)) (.sz (.sx (.sy .keep .pos) (.sy .keep .pos)) (.sx (.sy .keep .pos) (.sy .keep .pos)))))))))))))))

theorem win9p0Grid : gridCheck (2^384) win9p0Data ⟨58,64,64⟩ ⟨57,62,64⟩ ⟨57,64,64⟩
    win9p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win9p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win9p0 d h k ∨ rayInside (Icc (58/64:ℝ) (64/64)) (Icc (57/64:ℝ) (62/64)) (Icc (57/64:ℝ) (64/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win9p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 205803993164062500000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win9p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (4839/5000) (9307/10000) (2369/2500) (189/1000) = win9p0 d h k := by
  norm_num [win9p0,win9p0Data,boxEval,boxPowers,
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

def win9p1Data : List BoxTerm :=
  [(-36587376562500000000000000000000000000000000000000000000, 6, 8, 0),
   (-65857277812500000000000000000000000000000000000000000000, 6, 4, 4),
   (-29635775015625000000000000000000000000000000000000000000, 6, 0, 8),
   (1975718334375000000000000000000000000000000000000000000000, 5, 4, 1),
   (-1317145556250000000000000000000000000000000000000000000000, 5, 4, 0),
   (1778146500937500000000000000000000000000000000000000000000, 5, 0, 5),
   (-3141392151656250000000000000000000000000000000000000000000, 5, 0, 4),
   (-11735766906187500000000000000000000000000000000000000000000, 5, 0, 3),
   (2195242593750000000000000000000000000000000000000000000000, 4, 5, 0),
   (-3336768742500000000000000000000000000000000000000000000000, 4, 4, 0),
   (1975718334375000000000000000000000000000000000000000000000, 4, 1, 4),
   (-3003091868250000000000000000000000000000000000000000000000, 4, 0, 4),
   (120024888813281250000000000000000000000000000000000000000000, 4, 0, 2),
   (-23115904512187500000000000000000000000000000000000000000000, 4, 0, 1),
   (7705301504062500000000000000000000000000000000000000000000, 4, 0, 0),
   (-3636785230312500000000000000000000000000000000000000000000, 3, 4, 0),
   (-59271550031250000000000000000000000000000000000000000000000, 3, 1, 1),
   (39514366687500000000000000000000000000000000000000000000000, 3, 1, 0),
   (-1317145556250000000000000000000000000000000000000000000000, 3, 0, 4),
   (-144622582076250000000000000000000000000000000000000000000000, 3, 0, 1),
   (-13118769740250000000000000000000000000000000000000000000000, 3, 0, 0),
   (-13039741006875000000000000000000000000000000000000000000000, 2, 3, 0),
   (130068123679687500000000000000000000000000000000000000000000, 2, 2, 0),
   (-160691757862500000000000000000000000000000000000000000000000, 2, 1, 0),
   (39514366687500000000000000000000000000000000000000000000000, 2, 0, 1),
   (125864865036038737693444421779952197325888067610810208040649, 2, 0, 0),
   (-21293853159375000000000000000000000000000000000000000000000, 1, 1, 0),
   (-14576410822500000000000000000000000000000000000000000000000, 1, 0, 0),
   (7097951053125000000000000000000000000000000000000000000000, 0, 0, 0)]

def win9p1 (d h k : ℝ) :=
  boxEval win9p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 205803993164062500000000000000000000000000000000000000000000

def win9p1Tree : GridProof :=
  (.sy .pos (.sz .pos (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz .pos .pos)) (.sx .pos (.sz .pos (.sx .pos (.sy (.sz (.sx (.sy .pos (.sy (.sz .pos (.sx .pos .keep)) (.sz .pos (.sx .pos .keep)))) (.sy (.sx (.sz .pos (.sz (.sy .pos .keep) (.sx (.sy .pos .keep) (.sy .pos .keep)))) (.sz (.sx (.sz .pos (.sy .pos .keep)) (.sz .pos (.sy .pos .keep))) (.sz (.sx (.sy .pos .keep) (.sy .pos .keep)) (.sx (.sy .pos .keep) (.sy .pos .keep))))) (.sx (.sz .pos .keep) (.sz (.sx (.sy (.sz .pos .keep) .pos) (.sy (.sz .pos .keep) .pos)) .keep)))) (.sx (.sy (.sz (.sz (.sy .pos (.sx .pos .keep)) (.sy .pos (.sx .pos .keep))) .pos) (.sz (.sy (.sz (.sx .pos .keep) (.sx .pos .keep)) (.sz (.sx .pos .keep) (.sx .pos .keep))) (.sy (.sx .pos .keep) (.sx .pos .keep)))) (.sy (.sx (.sx (.sz (.sz (.sy .pos .keep) (.sy .pos .keep)) .pos) (.sz (.sy .pos .keep) .pos)) (.sz (.sy .pos .keep) .pos)) .keep))) (.sz (.sx .pos (.sx .pos (.sx (.sy (.sy (.sz .pos .keep) .pos) .pos) (.sy (.sy (.sz .pos .keep) .pos) .pos)))) (.sx (.sz (.sx .pos (.sz .pos (.sx .pos (.sy .keep .pos)))) (.sy (.sz (.sy (.sx .pos .keep) .pos) (.sy (.sx .pos .keep) .pos)) .pos)) (.sz (.sx (.sy .keep .pos) (.sy .keep .pos)) (.sx (.sy .keep .pos) (.sy .keep .pos)))))))))))))))

theorem win9p1Grid : gridCheck (2^384) win9p1Data ⟨58,64,64⟩ ⟨57,62,64⟩ ⟨57,64,64⟩
    win9p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win9p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win9p1 d h k ∨ rayInside (Icc (58/64:ℝ) (64/64)) (Icc (57/64:ℝ) (62/64)) (Icc (57/64:ℝ) (64/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win9p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 205803993164062500000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win9p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (4839/5000) (9307/10000) (2369/2500) (99/500) = win9p1 d h k := by
  norm_num [win9p1,win9p1Data,boxEval,boxPowers,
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

theorem win9_proof {m : ℝ} (hm : m ∈ Icc (189/1000:ℝ) (99/500)) :
    rayWindow m (Icc (58/64:ℝ) (64/64)) (Icc (57/64:ℝ) (62/64)) (Icc (57/64:ℝ) (64/64)) := by
  apply ray_window_at hm (show rayTrialBox (4839/5000) (9307/10000) (2369/2500) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win9p0_eq hd]
    exact win9p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win9p1_eq hd]
    exact win9p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win9p0Data
#print axioms win9p0
#print axioms win9p0Tree
#print axioms win9p0Grid
#print axioms win9p0Pos1
#print axioms win9p0_eq
#print axioms win9p1Data
#print axioms win9p1
#print axioms win9p1Tree
#print axioms win9p1Grid
#print axioms win9p1Pos1
#print axioms win9p1_eq
#print axioms win9_proof

end
end MaisO51
