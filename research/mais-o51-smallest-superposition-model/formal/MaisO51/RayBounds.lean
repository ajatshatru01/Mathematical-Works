import MaisO51.CoCount

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def rayC (m : ℝ) := 19/75-m

theorem rayC_bounds {l m : ℝ} (hp : Admissible (coAt l)) (hm : MinimumAt (coAt l) m) :
    127/750 ≤ rayC m ∧ 194/1000 - rayC m ≤ 20000/18769*l := by
  obtain ⟨z,hz,hv⟩ := hm
  constructor
  · obtain ⟨y,hy⟩ := axis_family_exists (coAt l).S (coAt l).I
    have hh := (hz y).trans (axis_family_value hp y hy).2.le
    rw [hv] at hh
    norm_num [coAt,axisValue,vVal,muVal,qVal] at hh
    unfold rayC
    linarith
  · obtain ⟨hs,hu,_⟩ := co_feasible (c:=l)
      (show coBox (78/100) (86/100) (967/1000) by norm_num [coBox])
    have he := shape_loss hp (d:=78/100) (T:=137/100) (h:=86/100) (k:=78/100*(967/1000))
      (i:=.common) (by norm_num) (by norm_num) hs hu m
    have ht := hz (scalePoint (1/(78/100)) (86/100) (78/100*(967/1000)) (137/100))
    rw [hv] at ht
    have hn := mul_nonneg (sq_nonneg (137/100:ℝ)) (sub_nonneg.mpr ht)
    rw [he] at hn
    norm_num [shapeC,shapeA,shapeB,coAt,qVal,chartA,chartB,commonA,commonB,
      affineA,affineB,rowVariance,offset] at hn
    unfold rayC
    linarith

#print axioms rayC
#print axioms rayC_bounds

end
end MaisO51
