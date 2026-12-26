import MaisO51.ReciprocalCases
import MaisO51.PhaseEvents

namespace MaisO51
noncomputable section
variable {p : Parameters} {z : Config}

theorem dual_involutive (hp : Admissible p) : dual (dual p) = p := by
  have hi := hp.1.2.2
  have el : p.lam/p.I/(1/p.I) = p.lam := by field_simp
  simp only [dual,one_div_one_div,el]

theorem reverse_corner (x : Config) (j : Bool) (i : Fin 4) :
    corner (reverseOrder x) (!j) i = corner x j i := by
  cases j <;> simp [corner,reverseOrder,flipWeights,exchangeFeatures,mul_comm]

theorem reverse_distance (x y : Config) :
    configDistSq (reverseOrder x) (reverseOrder y) = configDistSq x y := by
  simp only [configDistSq,reverseOrder,flipWeights,exchangeFeatures]
  ring

theorem reverse_side (hp : Admissible p) {s : Bool} {P Q : Config → Prop}
    (e : ∀ y, P y → Q (reverseOrder y)) (h : SideLimit p s z P) :
    SideLimit (dual p) s (reverseOrder z) Q := by
  intro ε he
  have hi := hp.1.2.2
  let δ := min ε (ε*p.I)
  have hd : 0 < δ := lt_min he (mul_pos he hi)
  obtain ⟨l,y,hl,hs,ha,hy,ht,hx⟩ := h δ hd
  refine ⟨l/p.I,reverseOrder y,div_pos hl hi,?_,?_,reverse_rep (p:=⟨p.S,p.I,l⟩) ⟨hp.1,hl⟩ hy,e y ht,?_⟩
  · cases s <;> simpa [dual,div_lt_div_iff_of_pos_right hi] using hs
  · simp only [dual,← sub_div,abs_div,abs_of_pos hi]
    exact (div_lt_iff₀ hi).mpr (ha.trans_le (min_le_right _ _))
  · rw [reverse_distance]
    exact hx.trans_le (pow_le_pow_left₀ hd.le (min_le_left _ _) _)

theorem reverse_plain (hp : Admissible p) {s : Bool} :
    SideLimit p s z (fun _ => True) ↔
      SideLimit (dual p) s (reverseOrder z) (fun _ => True) := by
  refine ⟨reverse_side hp (fun _ h => h),fun h => ?_⟩
  have e := reverse_side (dual_admissible hp) (Q:=fun _ => True) (fun _ h => h) h
  rwa [dual_involutive hp,reverse_twice] at e

theorem reverse_event (e : Event) (h : Occurs e p) : Occurs e (dual p) := by
  obtain ⟨hp,h⟩ := h
  refine ⟨dual_admissible hp,?_⟩
  have inj : Function.Injective reverseOrder := Function.LeftInverse.injective reverse_twice
  cases e with
  | tie =>
    obtain ⟨x,y,hx,hy,hn⟩ := h
    refine ⟨_,_,(reciprocal_winner hp x).mp hx,(reciprocal_winner hp y).mp hy,?_⟩
    rintro (he|he)
    · exact hn (Or.inl (congrArg exchangeFeatures he))
    · exact hn (Or.inr (congrArg exchangeFeatures he))
  | nonaxisTie =>
    obtain ⟨x,y,hx,hy,hn⟩ := h
    exact ⟨_,_,reverse_rep hp hx,reverse_rep hp hy,fun h' => hn (inj h')⟩
  | coexistence => exact reciprocal_coexist hp h
  | interfaceHit =>
    obtain ⟨x,j,i,hx,he⟩ := h
    exact ⟨_,!j,i,reverse_rep hp hx,(reverse_corner x j i).trans he⟩
  | activation =>
    obtain ⟨x,j,i,b,hx,hl,hr⟩ := h
    refine ⟨_,!j,i,b,reverse_rep hp hx,reverse_side hp ?_ hl,reverse_side hp ?_ hr⟩ <;>
      intro y hy <;> simpa only [activeCorner,reverse_corner] using hy
  | exchange =>
    obtain ⟨x,y,hx,hy,hn,a,b,c,d⟩ := h
    exact ⟨_,_,reverse_rep hp hx,reverse_rep hp hy,fun h' => hn (inj h'),
      (reverse_plain hp).mp a,mt (reverse_plain hp).mpr b,
      (reverse_plain hp).mp c,mt (reverse_plain hp).mpr d⟩
  | disappearance => exact cut_swap hp.1 h

theorem reciprocal_events (hp : Admissible p) (e : Event) :
    Occurs e (dual p) ↔ Occurs e p := by
  refine ⟨fun h => ?_,reverse_event e⟩
  have he := reverse_event e h
  rwa [dual_involutive hp] at he


def beatsAxis (p : Parameters) := ∃ z, loss p z < axisValue p.S p.I

theorem trial_compare (p : Parameters) (m : ℝ) (hp : Admissible p) (r T h k : ℝ) (i : WeakKind)
    (hr : 0 < r) (ht : 0 < T)
    (hs : closedChamber (weakCode .common) r (-1) (1-h))
    (hw : closedChamber (weakCode i) (1/r) (-1) (1-k))
    (he : ((1+p.I)*qVal p.S/3-m)*T^2 -
      T*(chartB .common p.S r h + p.I*chartB i p.S (1/r) k) +
      (chartA .common p.S r h + p.I*chartA i p.S (1/r) k) + 2*p.lam < 0) :
    ∃ z, loss p z < m := by
  obtain ⟨u,v⟩ := chart_values hp.1.1 hp.1.2.1 hr.ne' hs
  obtain ⟨w,z⟩ := chart_values hp.1.1 hp.1.2.1 (one_div_pos.mpr hr).ne' hw
  have e := scale_identity hp hr ht h k m
  rw [u,v,w,z] at e
  exact ⟨_,sub_neg.mp (neg_of_mul_neg_right (e.trans_lt he) (sq_nonneg T))⟩

theorem beats_swap {p : Parameters} (hp : Admissible p) (h : beatsAxis (dual p)) :
    beatsAxis p := by
  obtain ⟨z,hz⟩ := h
  refine ⟨exchangeFeatures z,?_⟩
  rw [loss_exchange p hp.1,exchange_twice]
  rw [axis_swap hp.1.2.2]
  exact mul_lt_mul_of_pos_left hz hp.1.2.2

theorem fixed_fifth : ∃ z, loss ⟨1/5,1,1/200⟩ z < 1066/10000 := by
  refine trial_compare _ _ ?_ (489/100) (494/100) (62/100) (-129/100) .affine ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Admissible,RayDomain,closedChamber,closedSide,weakCode,chartA,
    chartB,commonA,commonB,affineA,affineB,offset,rowVariance,axisValue,vVal,muVal,qVal]

theorem fixed_third : ∃ z, loss ⟨1/3,1,3987/1000000⟩ z < 10949195/100000000 := by
  refine trial_compare _ _ ?_ (217363/100000) (239725/100000) (66149/100000) (2099/100000) .common ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [Admissible,RayDomain,closedChamber,closedSide,weakCode,chartA,
    chartB,commonA,commonB,affineA,affineB,offset,rowVariance,axisValue,vVal,muVal,qVal]

theorem fixed_four_fifths : beatsAxis ⟨4/5,5,1/100⟩ := by
  apply beats_swap (by norm_num [Admissible,RayDomain])
  unfold beatsAxis
  refine trial_compare _ _ ?_ (144/100) (14/10) (99/100) (92/100) .mixed ?_ ?_ ?_ ?_ ?_
  all_goals norm_num [dual,Admissible,RayDomain,closedChamber,closedSide,weakCode,chartA,
    chartB,commonA,commonB,affineA,affineB,offset,rowVariance,axisValue,vVal,muVal,qVal]

theorem beats_super {p : Parameters} (hp : Admissible p) (h : beatsAxis p) :
    Superposition p ∧ ∀ c, Cut p.S p.I c → p.lam < c := by
  obtain ⟨z,hz⟩ := h
  refine ⟨?_,fun c hc => (hc.2 _ hp.2).mp ⟨hp.2,z,hz⟩⟩
  rintro ⟨x,hx,ha⟩
  exact (not_lt.mpr (axis_lower hp x ha)) ((hx z).trans_lt hz)

#print axioms dual_involutive
#print axioms reverse_corner
#print axioms reverse_distance
#print axioms reverse_side
#print axioms reverse_plain
#print axioms reverse_event
#print axioms reciprocal_events
#print axioms beatsAxis
#print axioms trial_compare
#print axioms beats_swap
#print axioms fixed_fifth
#print axioms fixed_third
#print axioms fixed_four_fifths
#print axioms beats_super

end
end MaisO51
