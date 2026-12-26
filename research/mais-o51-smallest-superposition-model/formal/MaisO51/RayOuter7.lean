import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win7p0Data : List BoxTerm :=
  [(-33690769140625000000000000000000000000000000000000000000, 6, 8, 0),
   (-60643384453125000000000000000000000000000000000000000000, 6, 4, 4),
   (-27289523003906250000000000000000000000000000000000000000, 6, 0, 8),
   (1819301533593750000000000000000000000000000000000000000000, 5, 4, 1),
   (-1212867689062500000000000000000000000000000000000000000000, 5, 4, 0),
   (1637371380234375000000000000000000000000000000000000000000, 5, 0, 5),
   (-2719855792722656250000000000000000000000000000000000000000, 5, 0, 4),
   (-9769649235398437500000000000000000000000000000000000000000, 5, 0, 3),
   (2021446148437500000000000000000000000000000000000000000000, 4, 5, 0),
   (-3072598145625000000000000000000000000000000000000000000000, 4, 4, 0),
   (1819301533593750000000000000000000000000000000000000000000, 4, 1, 4),
   (-2765338331062500000000000000000000000000000000000000000000, 4, 0, 4),
   (97560044738964843750000000000000000000000000000000000000000, 4, 0, 2),
   (-16100818572304687500000000000000000000000000000000000000000, 4, 0, 1),
   (5366939524101562500000000000000000000000000000000000000000, 4, 0, 0),
   (-3156825068476562500000000000000000000000000000000000000000, 3, 4, 0),
   (-54579046007812500000000000000000000000000000000000000000000, 3, 1, 1),
   (36386030671875000000000000000000000000000000000000000000000, 3, 1, 0),
   (-1212867689062500000000000000000000000000000000000000000000, 3, 0, 4),
   (-112432834776093750000000000000000000000000000000000000000000, 3, 0, 1),
   (-16228169679656250000000000000000000000000000000000000000000, 3, 0, 0),
   (-10855165817109375000000000000000000000000000000000000000000, 2, 3, 0),
   (105367880487304687500000000000000000000000000000000000000000, 2, 2, 0),
   (-124925371973437500000000000000000000000000000000000000000000, 2, 1, 0),
   (36386030671875000000000000000000000000000000000000000000000, 2, 0, 1),
   (99362397251537861608472303936725784277673700319071769395809, 2, 0, 0),
   (-13846906116796875000000000000000000000000000000000000000000, 1, 1, 0),
   (-18031299644062500000000000000000000000000000000000000000000, 1, 0, 0),
   (4615635372265625000000000000000000000000000000000000000000, 0, 0, 0)]

def win7p0 (d h k : ℝ) :=
  boxEval win7p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 189510576416015625000000000000000000000000000000000000000000

def win7p0Tree : GridProof :=
  (.sy .pos (.sz (.sx .pos .pos) (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos .pos) (.sx .pos (.sz (.sx (.sz (.sx .pos (.sx .pos (.sy .pos (.sy .pos (.sz .pos (.sy .pos .keep)))))) (.sx .pos (.sz (.sx (.sy .pos (.sy .pos (.sy .pos .keep))) (.sy .pos (.sy .pos (.sy .pos .keep)))) (.sx (.sy .pos (.sy .pos (.sy .pos .keep))) (.sy .pos (.sy .pos (.sy .pos .keep))))))) (.sz (.sx (.sy .pos (.sy .pos (.sz .pos (.sx (.sy .pos .keep) .pos)))) .pos) (.sz (.sy .pos (.sy .pos (.sx (.sx (.sy .pos .keep) .pos) .pos))) .pos))) (.sx .pos .pos))))) (.sx .pos (.sz (.sx .pos .pos) (.sx (.sz .pos (.sy (.sy .pos .pos) .pos)) (.sz (.sx (.sy (.sy (.sz (.sy (.sx .pos (.sx .pos (.sz .pos .keep))) .pos) .keep) (.sz .pos (.sx .pos (.sx (.sy .keep .pos) (.sz .pos (.sy .keep .pos)))))) .pos) (.sy (.sy (.sz (.sx (.sy (.sx (.sz .pos .keep) .pos) (.sx .pos (.sz .pos .keep))) (.sy .pos .pos)) (.sy (.sx .keep .pos) (.sz (.sx .keep .pos) (.sx .keep .pos)))) (.sz .pos (.sz (.sx (.sx .pos .pos) .pos) (.sx (.sy .keep .pos) .pos)))) .pos)) (.sy (.sx (.sy (.sx (.sy (.sx (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos)) (.sz (.sx (.sz .keep .pos) (.sz .keep .pos)) .pos)) (.sx (.sy (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos)) (.sy .pos (.sz (.sz .keep .pos) .pos)))) (.sx (.sz .pos .pos) (.sz (.sx (.sz (.sy .keep .pos) .pos) (.sz (.sy .keep .pos) .pos)) .pos))) (.sy (.sy .pos (.sz (.sx (.sz .keep .pos) .pos) .pos)) (.sz (.sx (.sz (.sy .keep .pos) .pos) .pos) .pos))) .pos)))))))))))

theorem win7p0Grid : gridCheck (2^384) win7p0Data ⟨56,62,64⟩ ⟨55,59,64⟩ ⟨57,61,64⟩
    win7p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win7p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win7p0 d h k ∨ rayInside (Icc (56/64:ℝ) (62/64)) (Icc (55/64:ℝ) (59/64)) (Icc (57/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win7p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 189510576416015625000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win7p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (9287/10000) (2229/2500) (4633/5000) (179/1000) = win7p0 d h k := by
  norm_num [win7p0,win7p0Data,boxEval,boxPowers,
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

def win7p1Data : List BoxTerm :=
  [(-33690769140625000000000000000000000000000000000000000000, 6, 8, 0),
   (-60643384453125000000000000000000000000000000000000000000, 6, 4, 4),
   (-27289523003906250000000000000000000000000000000000000000, 6, 0, 8),
   (1819301533593750000000000000000000000000000000000000000000, 5, 4, 1),
   (-1212867689062500000000000000000000000000000000000000000000, 5, 4, 0),
   (1637371380234375000000000000000000000000000000000000000000, 5, 0, 5),
   (-2756241823394531250000000000000000000000000000000000000000, 5, 0, 4),
   (-9987965419429687500000000000000000000000000000000000000000, 5, 0, 3),
   (2021446148437500000000000000000000000000000000000000000000, 4, 5, 0),
   (-3072598145625000000000000000000000000000000000000000000000, 4, 4, 0),
   (1819301533593750000000000000000000000000000000000000000000, 4, 1, 4),
   (-2765338331062500000000000000000000000000000000000000000000, 4, 0, 4),
   (100288997039355468750000000000000000000000000000000000000000, 4, 0, 2),
   (-17192399492460937500000000000000000000000000000000000000000, 4, 0, 1),
   (5730799830820312500000000000000000000000000000000000000000, 4, 0, 0),
   (-3197253991445312500000000000000000000000000000000000000000, 3, 4, 0),
   (-54579046007812500000000000000000000000000000000000000000000, 3, 1, 1),
   (36386030671875000000000000000000000000000000000000000000000, 3, 1, 0),
   (-1212867689062500000000000000000000000000000000000000000000, 3, 0, 4),
   (-116799158456718750000000000000000000000000000000000000000000, 3, 0, 1),
   (-15354904943531250000000000000000000000000000000000000000000, 3, 0, 0),
   (-11097739354921875000000000000000000000000000000000000000000, 2, 3, 0),
   (108400049709960937500000000000000000000000000000000000000000, 2, 2, 0),
   (-129776842729687500000000000000000000000000000000000000000000, 2, 1, 0),
   (36386030671875000000000000000000000000000000000000000000000, 2, 0, 1),
   (102768756812946746324559632149645151744398700319071769395809, 2, 0, 0),
   (-15059773805859375000000000000000000000000000000000000000000, 1, 1, 0),
   (-17061005492812500000000000000000000000000000000000000000000, 1, 0, 0),
   (5019924601953125000000000000000000000000000000000000000000, 0, 0, 0)]

def win7p1 (d h k : ℝ) :=
  boxEval win7p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 189510576416015625000000000000000000000000000000000000000000

def win7p1Tree : GridProof :=
  (.sy .pos (.sz (.sx .pos .pos) (.sx .pos (.sy .pos (.sz .pos (.sy (.sx .pos (.sz (.sx .pos .pos) (.sx .pos (.sz (.sx (.sz (.sx .pos (.sx .pos (.sy .pos (.sy .pos (.sz .pos (.sy .pos .keep)))))) (.sx .pos (.sz (.sx (.sy .pos (.sy .pos (.sy .pos .keep))) (.sy .pos (.sy .pos (.sy .pos .keep)))) (.sx (.sy .pos (.sy .pos (.sy .pos .keep))) (.sy .pos (.sy .pos (.sy .pos .keep))))))) (.sz (.sx (.sy .pos (.sy .pos (.sz .pos (.sx (.sy .pos .keep) .pos)))) .pos) (.sz (.sy .pos (.sy .pos (.sx (.sx (.sy .pos .keep) .pos) .pos))) .pos))) (.sx .pos .pos))))) (.sx .pos (.sz (.sx .pos .pos) (.sx (.sz .pos (.sy (.sy .pos .pos) .pos)) (.sz (.sx (.sy (.sy (.sz (.sy (.sx .pos (.sx .pos (.sz .pos .keep))) .pos) .keep) (.sz .pos (.sx .pos (.sx (.sy .keep .pos) (.sz .pos (.sy .keep .pos)))))) .pos) (.sy (.sy (.sz (.sx (.sy (.sx (.sz .pos .keep) .pos) (.sx .pos (.sz .pos .keep))) (.sy .pos .pos)) (.sy (.sx .keep .pos) (.sz (.sx .keep .pos) (.sx .keep .pos)))) (.sz .pos (.sz (.sx (.sx .pos .pos) .pos) (.sx (.sy .keep .pos) .pos)))) .pos)) (.sy (.sx (.sy (.sx (.sy (.sx (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos)) (.sz (.sx (.sz .keep .pos) (.sz .keep .pos)) .pos)) (.sx (.sy (.sz (.sz .keep .pos) .pos) (.sz (.sz .keep .pos) .pos)) (.sy .pos (.sz (.sz .keep .pos) .pos)))) (.sx (.sz .pos .pos) (.sz (.sx (.sz (.sy .keep .pos) .pos) (.sz (.sy .keep .pos) .pos)) .pos))) (.sy (.sy .pos (.sz (.sx (.sz .keep .pos) .pos) .pos)) (.sz (.sx (.sz (.sy .keep .pos) .pos) .pos) .pos))) .pos)))))))))))

theorem win7p1Grid : gridCheck (2^384) win7p1Data ⟨56,62,64⟩ ⟨55,59,64⟩ ⟨57,61,64⟩
    win7p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win7p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win7p1 d h k ∨ rayInside (Icc (56/64:ℝ) (62/64)) (Icc (55/64:ℝ) (59/64)) (Icc (57/64:ℝ) (61/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win7p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 189510576416015625000000000000000000000000000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win7p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (9287/10000) (2229/2500) (4633/5000) (183/1000) = win7p1 d h k := by
  norm_num [win7p1,win7p1Data,boxEval,boxPowers,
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

theorem win7_proof {m : ℝ} (hm : m ∈ Icc (179/1000:ℝ) (183/1000)) :
    rayWindow m (Icc (56/64:ℝ) (62/64)) (Icc (55/64:ℝ) (59/64)) (Icc (57/64:ℝ) (61/64)) := by
  apply ray_window_at hm (show rayTrialBox (9287/10000) (2229/2500) (4633/5000) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win7p0_eq hd]
    exact win7p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win7p1_eq hd]
    exact win7p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win7p0Data
#print axioms win7p0
#print axioms win7p0Tree
#print axioms win7p0Grid
#print axioms win7p0Pos1
#print axioms win7p0_eq
#print axioms win7p1Data
#print axioms win7p1
#print axioms win7p1Tree
#print axioms win7p1Grid
#print axioms win7p1Pos1
#print axioms win7p1_eq
#print axioms win7_proof

end
end MaisO51
