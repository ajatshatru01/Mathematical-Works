import MaisO51.SymmetricSlope

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def symLevel (q x : ℝ) := symmetricB q x * slopeB q x / slopeA q x

theorem symA_neg {q x : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    slopeA q x < 0 := by
  have a := hq.1
  have b := hx.1
  have c := sub_pos.mpr hq.2
  unfold slopeA
  linarith [hx.2,show 0 < q^2*x^3 by positivity,show 0 < q*(1-q)*x^2 by positivity]

theorem level_deriv {q x : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (symLevel q) (q^2*turnW q x/(slopeA q x)^2) x := by
  apply symDerEq (((symmetricB_der q x).mul (slopeB_der q x)).div (slopeA_der q x)
    (symA_neg hq hx).ne)
  unfold symmetricB slopeA slopeB secondA secondB turnW
  ring

theorem level_repeat {q a b : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (hb : b < 1) (hab : a < b) (he : symLevel q a = symLevel q b) :
    ∃ x ∈ Ioo a b, turnW q x = 0 := by
  have hh : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hf : ContinuousOn (symLevel q) (Icc a b) :=
    fun _ hx => (level_deriv hq (hh hx)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,eh⟩ := exists_hasDerivAt_eq_zero
    (f':=fun x => q^2*turnW q x/(slopeA q x)^2) hab hf he
    (fun _ h => level_deriv hq (hh (Ioo_subset_Icc_self h)))
  have hn := symA_neg hq (hh (Ioo_subset_Icc_self hx))
  exact ⟨x,hx,(mul_eq_zero.mp ((div_eq_zero_iff.mp eh).resolve_right
    (pow_ne_zero _ hn.ne))).resolve_left (pow_ne_zero _ hq.1.ne')⟩

def symExcess (q C l x : ℝ) := 2*C*(symmetricA q x+l)-(symmetricB q x)^2

theorem symExcess_der (q C l x : ℝ) :
    HasDerivAt (symExcess q C l) (2*C*slopeA q x - 2*symmetricB q x*slopeB q x) x := by
  refine symDerEq ((((symmetricA_der q x).add_const l).const_mul (2*C)).sub
    ((symmetricB_der q x).pow 2)) ?_
  ring

theorem symExcess_unique {q C l : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (hp : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ symExcess q C l x)
    {a b : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ea : symExcess q C l a = 0) (eb : symExcess q C l b = 0) : a = b := by
  have aux {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
      (ex : symExcess q C l x = 0) (ey : symExcess q C l y = 0) (hlt : x < y) : False := by
    have hlevel (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (e : symExcess q C l t = 0) :
        symLevel q t = C := by
      have hm : IsLocalMin (symExcess q C l) t :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => e.le.trans (hp s hs)
      have hd := hm.hasDerivAt_eq_zero (symExcess_der q C l t)
      rw [symLevel,div_eq_iff (symA_neg hq ht).ne]
      linarith only [hd]
    have hf : ContinuousOn (symExcess q C l) (Icc x y) :=
      fun t _ => (symExcess_der q C l t).continuousAt.continuousWithinAt
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero
      (f':=fun t => 2*C*slopeA q t - 2*symmetricB q t*slopeB q t)
      hlt hf (ex.trans ey.symm) (fun t _ => symExcess_der q C l t)
    have hz0 := hx.1.trans hz.1
    have hz1 := hz.2.trans hy.2
    have ez : symLevel q z = C := by
      rw [symLevel,div_eq_iff (symA_neg hq ⟨hz0,hz1⟩).ne]
      linarith only [hz']
    obtain ⟨u,hu,eu⟩ := level_repeat hq hx.1 hz1 hz.1 ((hlevel x hx ex).trans ez.symm)
    obtain ⟨v,hv,ev⟩ := level_repeat hq hz0 hy.2 hz.2 (ez.trans (hlevel y hy ey).symm)
    exact turn_zero_unique hq (hx.1.trans hu.1) (hv.2.trans hy.2) (hu.2.trans hv.1) eu ev
  exact le_antisymm (le_of_not_gt (aux hb ha eb ea)) (le_of_not_gt (aux ha hb ea eb))

#print axioms symLevel
#print axioms symA_neg
#print axioms level_deriv
#print axioms level_repeat
#print axioms symExcess
#print axioms symExcess_der
#print axioms symExcess_unique

end
end MaisO51
