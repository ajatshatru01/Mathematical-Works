import MaisO51.GridCheck
import MaisO51.RayWindow

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 44000000
set_option maxRecDepth 4096

def win1p0Data : List BoxTerm :=
  [(-541936606168746948242187500000000000000000000, 6, 8, 0),
   (-975485891103744506835937500000000000000000000, 6, 4, 4),
   (-438968650996685028076171875000000000000000000, 6, 0, 8),
   (29264576733112335205078125000000000000000000000, 5, 4, 1),
   (-19509717822074890136718750000000000000000000000, 5, 4, 0),
   (26338119059801101684570312500000000000000000000, 5, 0, 5),
   (-42433636263012886047363281250000000000000000000, 5, 0, 4),
   (-149249341338872909545898437500000000000000000000, 5, 0, 3),
   (32516196370124816894531250000000000000000000000, 4, 5, 0),
   (-49424618482589721679687500000000000000000000000, 4, 4, 0),
   (29264576733112335205078125000000000000000000000, 4, 1, 4),
   (-44482156634330749511718750000000000000000000000, 4, 0, 4),
   (1470544980838894844055175781250000000000000000000, 4, 0, 2),
   (-219484325498342514038085937500000000000000000000, 4, 0, 1),
   (73161441832780838012695312500000000000000000000, 4, 0, 0),
   (-49316231161355972290039062500000000000000000000, 3, 4, 0),
   (-877937301993370056152343750000000000000000000000, 3, 1, 1),
   (585291534662246704101562500000000000000000000000, 3, 1, 0),
   (-19509717822074890136718750000000000000000000000, 3, 0, 4),
   (-1650522127747535705566406250000000000000000000000, 3, 0, 1),
   (-292645767331123352050781250000000000000000000000, 3, 0, 0),
   (-165832601487636566162109375000000000000000000000, 2, 3, 0),
   (1585164573043584823608398437500000000000000000000, 2, 2, 0),
   (-1833913475275039672851562500000000000000000000000, 2, 1, 0),
   (585291534662246704101562500000000000000000000000, 2, 0, 1),
   (1479386207214922291151261501011376130515705499491, 2, 0, 0),
   (-178839080035686492919921875000000000000000000000, 1, 1, 0),
   (-325161963701248168945312500000000000000000000000, 1, 0, 0),
   (59613026678562164306640625000000000000000000000, 0, 0, 0)]

def win1p0 (d h k : ℝ) :=
  boxEval win1p0Data (boxPowers d) (boxPowers h) (boxPowers k) / 3048393409699201583862304687500000000000000000000

def win1p0Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy (.sz .pos (.sy .pos .pos)) .pos) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos (.sx (.sy (.sz .pos (.sx .pos (.sz .pos .keep))) (.sx .pos (.sz .pos .pos))) (.sz .pos (.sy .pos .pos)))))) (.sx (.sy .pos (.sy .pos (.sz (.sy (.sx .pos .keep) (.sx .pos .keep)) (.sx (.sy .pos .pos) (.sy .pos (.sx (.sz .keep .pos) .pos)))))) (.sy .pos (.sy .pos (.sy (.sz (.sx .keep .pos) .pos) (.sz (.sx .keep .pos) .pos)))))) (.sy .pos (.sz .pos .pos)))) (.sz .pos (.sx (.sz .pos (.sx (.sz .pos .pos) .pos)) .pos)))))))))

theorem win1p0Grid : gridCheck (2^384) win1p0Data ⟨50,54,64⟩ ⟨54,56,64⟩ ⟨59,63,64⟩
    win1p0Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win1p0Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win1p0 d h k ∨ rayInside (Icc (50/64:ℝ) (54/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (63/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win1p0Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 3048393409699201583862304687500000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win1p0_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (506/625) (861/1000) (2381/2500) (17/100) = win1p0 d h k := by
  norm_num [win1p0,win1p0Data,boxEval,boxPowers,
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

def win1p1Data : List BoxTerm :=
  [(-5961302667856216430664062500000000000000000000, 6, 8, 0),
   (-10730344802141189575195312500000000000000000000, 6, 4, 4),
   (-4828655160963535308837890625000000000000000000, 6, 0, 8),
   (321910344064235687255859375000000000000000000000, 5, 4, 1),
   (-214606896042823791503906250000000000000000000000, 5, 4, 0),
   (289719309657812118530273437500000000000000000000, 5, 0, 5),
   (-467896685097366571426391601562500000000000000000, 5, 0, 4),
   (-1648502871952950954437255859375000000000000000000, 5, 0, 3),
   (357678160071372985839843750000000000000000000000, 4, 5, 0),
   (-543670803308486938476562500000000000000000000000, 4, 4, 0),
   (321910344064235687255859375000000000000000000000, 4, 1, 4),
   (-489303722977638244628906250000000000000000000000, 4, 0, 4),
   (16260496254544705152511596679687500000000000000000, 4, 0, 2),
   (-2448128166608512401580810546875000000000000000000, 4, 0, 1),
   (816042722202837467193603515625000000000000000000, 4, 0, 0),
   (-543730416335165500640869140625000000000000000000, 3, 4, 0),
   (-9657310321927070617675781250000000000000000000000, 3, 1, 1),
   (6438206881284713745117187500000000000000000000000, 3, 1, 0),
   (-214606896042823791503906250000000000000000000000, 3, 0, 4),
   (-18290945749729871749877929687500000000000000000000, 3, 0, 1),
   (-3192062971740961074829101562500000000000000000000, 3, 0, 0),
   (-1831669857725501060485839843750000000000000000000, 2, 3, 0),
   (17530700820498168468475341796875000000000000000000, 2, 2, 0),
   (-20323273055255413055419921875000000000000000000000, 2, 1, 0),
   (6438206881284713745117187500000000000000000000000, 2, 0, 1),
   (16371494766518047831642636235455384017704010494401, 2, 0, 0),
   (-2004786087200045585632324218750000000000000000000, 1, 1, 0),
   (-3546736635267734527587890625000000000000000000000, 1, 0, 0),
   (668262029066681861877441406250000000000000000000, 0, 0, 0)]

def win1p1 (d h k : ℝ) :=
  boxEval win1p1Data (boxPowers d) (boxPowers h) (boxPowers k) / 33532327506691217422485351562500000000000000000000

def win1p1Tree : GridProof :=
  (.sy (.sx .pos .pos) (.sx (.sx .pos .pos) (.sz .pos (.sy (.sz .pos .pos) (.sz .pos (.sx (.sy (.sz .pos (.sy .pos .pos)) .pos) (.sy (.sz (.sx .pos .pos) (.sx (.sz (.sy .pos (.sx (.sy .pos .pos) (.sy .pos (.sx (.sy (.sz .pos (.sx .pos (.sz .pos .keep))) (.sx .pos (.sz .pos .pos))) (.sz .pos (.sy .pos .pos)))))) (.sx (.sy .pos (.sy .pos (.sz (.sy (.sx .pos .keep) (.sx .pos .keep)) (.sx (.sy .pos .pos) (.sy .pos (.sx (.sz .keep .pos) .pos)))))) (.sy .pos (.sy .pos (.sy (.sz (.sx .keep .pos) .pos) (.sz (.sx .keep .pos) .pos)))))) (.sy .pos (.sz .pos .pos)))) (.sz .pos (.sx (.sz .pos (.sx (.sz .pos .pos) .pos)) .pos)))))))))

theorem win1p1Grid : gridCheck (2^384) win1p1Data ⟨50,54,64⟩ ⟨54,56,64⟩ ⟨59,63,64⟩
    win1p1Tree unitSpan unitSpan unitSpan = true := by decide +kernel

theorem win1p1Pos1 {d h k : ℝ}
    (hd : d ∈ Icc (0/1:ℝ) (1/1)) (hh : h ∈ Icc (0/1:ℝ) (1/1)) (hk : k ∈ Icc (0/1:ℝ) (1/1)) :
    0 < win1p1 d h k ∨ rayInside (Icc (50/64:ℝ) (54/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (63/64)) d h k := by
  norm_num at hd hh hk
  rcases grid_valid (unit_span hd) (unit_span hh) (unit_span hk) win1p1Grid with h1|h1
  · left
    exact div_pos h1 (by norm_num : (0:ℝ) < 33532327506691217422485351562500000000000000000000)
  · right
    simpa only [inTarget,rayInside,Nat.cast_ofNat] using h1

theorem win1p1_eq {d : ℝ} (hd : 0 < d) (h k : ℝ) :
    rayCompare (coAt 0) 1 .common d h (d*k) (506/625) (861/1000) (2381/2500) (1707/10000) = win1p1 d h k := by
  norm_num [win1p1,win1p1Data,boxEval,boxPowers,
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

theorem win1_proof {m : ℝ} (hm : m ∈ Icc (17/100:ℝ) (1707/10000)) :
    rayWindow m (Icc (50/64:ℝ) (54/64)) (Icc (54/64:ℝ) (56/64)) (Icc (59/64:ℝ) (63/64)) := by
  apply ray_window_at hm (show rayTrialBox (506/625) (861/1000) (2381/2500) by norm_num [rayTrialBox])
  · intro d h k hd hd' hh hk
    rw [win1p0_eq hd]
    exact win1p0Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)
  · intro d h k hd hd' hh hk
    rw [win1p1_eq hd]
    exact win1p1Pos1 (by norm_num; exact ⟨hd.le,hd'⟩) (by simpa using hh) (by simpa using hk)

#print axioms win1p0Data
#print axioms win1p0
#print axioms win1p0Tree
#print axioms win1p0Grid
#print axioms win1p0Pos1
#print axioms win1p0_eq
#print axioms win1p1Data
#print axioms win1p1
#print axioms win1p1Tree
#print axioms win1p1Grid
#print axioms win1p1Pos1
#print axioms win1p1_eq
#print axioms win1_proof

end
end MaisO51
