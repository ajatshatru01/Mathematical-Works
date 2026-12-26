import MaisO51.HalfReduction
import MaisO51.ReciprocalEvents
import MaisO51.AxisExamples

namespace MaisO51
noncomputable section
open Set

def tieValue (x : ℝ) :=
  (-378+1260*x-1050*x^2+156*x^3+114*x^4-60*x^5+x^8)/1950

def tieEquation (x : ℝ) := 1260-2100*x+468*x^2+456*x^3-300*x^4+8*x^7

def tieScale (x : ℝ) := 13 / (44-30*x+x^4)

theorem tie_shape_max {a x : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5))
    (he : tieEquation a = 0) (hx : x ∈ Icc (0:ℝ) 1) (hn : x ≠ a) :
    tieValue x < tieValue a := by
  have h0 : 0 < a := by linarith [ha.1]
  have hx0 := hx.1
  have hx1 := hx.2
  have ha1 := ha.2.le
  let f (u v : ℝ) := 156*(u+2*v)+114*(u^2+2*u*v+3*v^2) +
    (u^6+2*u^5*v+3*u^4*v^2+4*u^3*v^3+5*u^2*v^4+6*u*v^5+7*v^6)
  have hu : f x a ≤ f 1 (4/5) := by unfold f; gcongr
  have h : f x a < 1050 := hu.trans_lt (by norm_num [f])
  have hg : 0 < (x-a)^2*(1050-f x a+60*(x^3+2*x^2*a+3*x*a^2+4*a^3)) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (add_pos (sub_pos.mpr h) (by positivity))
  have e := congrArg (fun z : ℝ => (x-a)*z) he
  dsimp only [tieEquation] at e
  unfold f at hg
  unfold tieValue
  linarith only [e,hg]

theorem tie_root : ∃! a ∈ Ioo (79/100:ℝ) (4/5), tieEquation a = 0 := by
  have hc : Continuous tieEquation := by unfold tieEquation; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (by norm_num : (79:ℝ)/100 ≤ 4/5)
    hc.continuousOn (show (0:ℝ) ∈ Icc (tieEquation (4/5)) (tieEquation (79/100)) by
      norm_num [tieEquation])
  have ht : x ∈ Ioo (79/100:ℝ) (4/5) := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩ <;> intro h <;>
      subst x <;> norm_num [tieEquation] at he
  have sub : Ioo (79/100 : ℝ) (4/5) ⊆ Icc (0:ℝ) 1 :=
    fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨x,⟨ht,he⟩,fun y hy => ?_⟩
  by_contra hn
  exact (tie_shape_max ht he (sub hy.1) hn).asymm (tie_shape_max hy.1 hy.2 (sub ht) (Ne.symm hn))

theorem tie_lower {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0) :
    1/30 < tieValue a := by
  have h := tie_shape_max ha he (x:=4/5) (by norm_num) ha.2.ne'
  exact lt_trans (by norm_num [tieValue]) h

theorem tie_loss {r x l : ℝ} (hl : 0 < l) (hr : 0 < r) (hx : x ∈ Icc (0:ℝ) 1) :
    loss ⟨3/5,1,l⟩ (halfPoint r (1-x)) - axisValue (3/5) 1 =
      (13-r*(44-30*x+x^4))^2/975 + 2*r^2*(l-tieValue x) := by
  have hp : Admissible ⟨3/5,1,l⟩ := ⟨⟨by norm_num,by norm_num,one_pos⟩,hl⟩
  have hch : closedChamber (weakCode .common) 1 (-1) (1-x) := by
    norm_num [closedChamber,closedSide,weakCode]
    all_goals repeat' first | constructor | linarith [hx.1,hx.2]
  obtain ⟨u,v⟩ := chart_values (S:=3/5) (by norm_num) (by norm_num) one_ne_zero hch
  have e := scale_identity hp one_pos (one_div_pos.mpr hr) x x (axisValue (3/5) 1)
  have eq : r / Real.sqrt r = Real.sqrt r := (div_eq_iff (Real.sqrt_pos.mpr hr).ne').mpr
    (by rw [← sq,Real.sq_sqrt hr.le])
  have he : scalePoint 1 x x (1/r) = halfPoint r (1-x) := by
    simp [scalePoint,chartMap,halfPoint,neg_div,eq,mul_comm]
  rw [he] at e
  simp only [div_one,u,v] at e
  apply mul_left_cancel₀ (show (1/r)^2 ≠ 0 by positivity)
  rw [e]
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,
    tieValue,axisValue,vVal,muVal,qVal]
  field_simp
  ring

theorem tie_witness {a : ℝ} (ha : a ∈ Ioo (79/100:ℝ) (4/5)) (he : tieEquation a = 0) :
    0 < tieScale a ∧ loss ⟨3/5,1,tieValue a⟩ (halfPoint (tieScale a) (1-a)) =
      axisValue (3/5) 1 ∧ ∀ c, Cut (3/5) 1 c → tieValue a ≤ c := by
  have h : a ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hd : 0 < 44-30*a+a^4 := by linarith [h.2,pow_nonneg h.1 4]
  have hr : 0 < tieScale a := div_pos (by norm_num) hd
  have hl := lt_trans (by norm_num : (0:ℝ)<1/30) (tie_lower ha he)
  have aux (l : ℝ) (hp : 0 < l) : loss ⟨3/5,1,l⟩ (halfPoint (tieScale a) (1-a)) -
      axisValue (3/5) 1 = 2*(tieScale a)^2*(l-tieValue a) := by
    rw [tie_loss hp hr h,show tieScale a * (44-30*a+a^4) = 13 from div_mul_cancel₀ _ hd.ne']
    ring
  refine ⟨hr,sub_eq_zero.mp (by rw [aux _ hl]; ring),fun c hc => ?_⟩
  by_contra! hn
  obtain ⟨l,hlc,hlu⟩ := exists_between hn
  have hp := hc.1.trans_lt hlc
  apply lt_asymm hlc
  apply (hc.2 l hp).mp
  exact ⟨hp,halfPoint (tieScale a) (1-a),sub_neg.mp ((aux l hp).trans_lt
    (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlu)))⟩


theorem sparse_coexistence {S I c : ℝ} (h : RayDomain S I) (hc : Cut S I c)
    (hi : I ≤ qVal S) (hp : 0 < c) :
    Coexistence ⟨S,I,c⟩ ∧ Coexistence ⟨S,1/I,c/I⟩ := by
  have hu : I ≤ 1 := by unfold qVal at hi; linarith [h.1]
  have hv := (vVal_bounds h.1 h.2.1).1
  have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) hv.le
  have e := forced_coexistence h hc hp hu (by linarith)
  exact ⟨e,reciprocal_coexist ⟨h,hp⟩ e⟩

theorem sparse_trial {q : ℝ} (hq : 0 < q) (hu : q ≤ 1/12) :
    axisValue (1-q) q - loss ⟨1-q,q,q^2/10⟩ (scalePoint (4/3) 1 1 (4/3)) =
      q^2*(51/1280-1777*q/4096) := by
  have h : RayDomain (1-q) q := ⟨by linarith,by linarith,hq⟩
  have hp : Admissible ⟨1-q,q,q^2/10⟩ := ⟨h,by positivity⟩
  have hs : closedChamber (weakCode .common) (4/3) (-1) (1-1) := by
    norm_num [closedChamber,closedSide,weakCode]
  have hw : closedChamber (weakCode .mixed) (1/(4/3)) (-1) (1-1) := by
    norm_num [closedChamber,closedSide,weakCode]
  obtain ⟨u,v⟩ := chart_values h.1 h.2.1 (by norm_num : (4/3:ℝ) ≠ 0) hs
  obtain ⟨w,z⟩ := chart_values h.1 h.2.1 (by norm_num : (1/(4/3):ℝ) ≠ 0) hw
  have e := scale_identity hp (by norm_num : (0:ℝ)<4/3) (by norm_num : (0:ℝ)<4/3)
    1 1 (axisValue (1-q) q)
  simp only at e
  rw [u,v,w,z] at e
  have h1 : q ≤ 1 := by linarith
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,offset,rowVariance,
    axisValue,min_eq_right h1,vVal,muVal,qVal] at e ⊢
  linarith

theorem sparse_point {q c : ℝ} (hq : 0 < q) (hu : q ≤ 1/12) (hc : Cut (1-q) q c) :
    q^2/10 < c ∧ Superposition ⟨1-q,q,q^2/10⟩ ∧
    Superposition ⟨1-q,1/q,q/10⟩ ∧ Coexistence ⟨1-q,q,c⟩ ∧
    Coexistence ⟨1-q,1/q,c/q⟩ ∧
    (winners ⟨1-q,q,q^2/10⟩).ncard = (winners ⟨1-q,1/q,q/10⟩).ncard := by
  have h : RayDomain (1-q) q := ⟨by linarith,by linarith,hq⟩
  have hl : 0 < q^2/10 := by positivity
  have he : q^2/10 < c := (hc.2 _ hl).mp ⟨hl,scalePoint (4/3) 1 1 (4/3),sub_pos.mp
    (by rw [sparse_trial hq hu]; exact mul_pos (by positivity) (by linarith))⟩
  have hh := sparse_coexistence h hc (by unfold qVal; linarith) (hl.trans he)
  have hd : RayDomain (1-q) (1/q) := ⟨h.1,h.2.1,by positivity⟩
  have e : q^2/10/q = q/10 := by field_simp; ring
  have hm := reciprocal_count (p:=⟨1-q,q,q^2/10⟩) ⟨h,hl⟩
  simp only [dual,e] at hm
  refine ⟨he,(cut_super h hc hl).mpr he,?_,hh.1,hh.2,hm⟩
  exact (cut_super hd (cut_swap h hc) (by positivity)).mpr
    (e.symm.trans_lt (div_lt_div_of_pos_right he hq))

theorem unequal_cut_positive {c : ℝ} (hc : Cut (3/10) (99999/100000) c) : 1/1000 < c := by
  have h : Admissible ⟨3/10,99999/100000,1/1000⟩ := by norm_num [Admissible,RayDomain]
  have he : beatsAxis ⟨3/10,99999/100000,1/1000⟩ := by
    unfold beatsAxis
    refine trial_compare _ _ h 1 2 (3/10) (3/10) .common ?_ ?_ ?_ ?_ ?_
    all_goals norm_num [closedChamber,closedSide,weakCode,chartA,chartB,commonA,commonB,
      affineA,affineB,offset,rowVariance,axisValue,vVal,muVal,qVal]
  exact (beats_super h he).2 _ hc

theorem sparse_anchor {c : ℝ} (hc : Cut (1-(1/2)^60) ((1/2)^60) c) :
    let q : ℝ := (1/2)^60
    q^2/10 < c ∧ Superposition ⟨1-q,q,q^2/10⟩ ∧
    Superposition ⟨1-q,1/q,q/10⟩ ∧ Coexistence ⟨1-q,q,c⟩ ∧
    Coexistence ⟨1-q,1/q,c/q⟩ ∧
    (winners ⟨1-q,q,q^2/10⟩).ncard = (winners ⟨1-q,1/q,q/10⟩).ncard :=
  sparse_point (by norm_num) (by norm_num) hc

#print axioms tieValue
#print axioms tieEquation
#print axioms tieScale
#print axioms tie_shape_max
#print axioms tie_root
#print axioms tie_lower
#print axioms tie_loss
#print axioms tie_witness
#print axioms sparse_coexistence
#print axioms sparse_trial
#print axioms sparse_point
#print axioms unequal_cut_positive
#print axioms sparse_anchor

end
end MaisO51
