import MaisO51.Disappearance
import MaisO51.WinnerCount

namespace MaisO51
noncomputable section
open Set

variable {p : Parameters}

theorem reciprocal_winner (hp : Admissible p) (z : Config) :
    Winner p z ↔ Winner (dual p) (exchangeFeatures z) := by
  constructor
  · intro h y
    have e := h (exchangeFeatures y)
    rw [loss_exchange p hp.1,loss_exchange p hp.1 (exchangeFeatures y),exchange_twice] at e
    exact le_of_mul_le_mul_left e hp.1.2.2
  · intro h y
    rw [loss_exchange p hp.1,loss_exchange p hp.1 y]
    exact mul_le_mul_of_nonneg_left (h _) hp.1.2.2.le

def reciprocal_fibre (hp : Admissible p) : ↥(winners p) ≃ ↥(winners (dual p)) where
  toFun z := ⟨exchangeFeatures z.val,(reciprocal_winner hp _).mp z.property⟩
  invFun z := ⟨exchangeFeatures z.val,(reciprocal_winner hp _).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem reciprocal_count (hp : Admissible p) :
    (winners p).ncard = (winners (dual p)).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_congr (reciprocal_fibre hp)

theorem reciprocal_minimum (hp : Admissible p) {m : ℝ} :
    MinimumAt p m ↔ MinimumAt (dual p) (m/p.I) := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨_,(reciprocal_winner hp z).mp hz,?_⟩
    rw [loss_exchange p hp.1,mul_div_cancel_left₀ _ hp.1.2.2.ne']
  · rintro ⟨z,hz,he⟩
    refine ⟨exchangeFeatures z,(reciprocal_winner hp _).mpr hz,?_⟩
    rw [loss_exchange p hp.1,exchange_twice,he,mul_div_cancel₀ _ hp.1.2.2.ne']

theorem reciprocal_coexist (hp : Admissible p) (h : Coexistence p) :
    Coexistence (dual p) := by
  obtain ⟨⟨x,hx,ha⟩,y,hy,hn⟩ := h
  exact ⟨⟨_,(reciprocal_winner hp x).mp hx,by simpa [Axis,exchangeFeatures,mul_comm] using ha⟩,
    ⟨_,(reciprocal_winner hp y).mp hy,by simpa [Axis,exchangeFeatures,mul_comm] using hn⟩⟩

theorem coexist_trial :
    axisValue (3/5) (9/10) - loss ⟨3/5,9/10,1/40⟩ ⟨9/10,-7/10,9/100,3/20⟩ =
      372094489/252105000000 := by
  have hp : Admissible ⟨3/5,9/10,1/40⟩ := by norm_num [Admissible,RayDomain]
  have hch : closedChamber (weakCode .common) (9/7) (-1) (1-6/7) := by
    norm_num [closedChamber,closedSide,weakCode]
  have hch' : closedChamber (weakCode .common) (1/(9/7)) (-1) (1-16/21) := by
    norm_num [closedChamber,closedSide,weakCode]
  obtain ⟨u,v⟩ := chart_values (S:=3/5) (by norm_num) (by norm_num)
    (by norm_num : (9/7:ℝ) ≠ 0) hch
  obtain ⟨u',v'⟩ := chart_values (S:=3/5) (by norm_num) (by norm_num)
    (by norm_num : (1/(9/7):ℝ) ≠ 0) hch'
  have e := scale_identity hp (by norm_num : (0:ℝ)<9/7) (by norm_num : (0:ℝ)<100/63)
    (6/7) (16/21) (axisValue (3/5) (9/10))
  simp only at e
  rw [u,v,u',v'] at e
  have sq : Real.sqrt (9/7/(100/63)) = 9/10 := by
    rw [show (9/7/(100/63):ℝ) = (9/10)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  unfold scalePoint chartMap at e
  simp only [sq] at e
  norm_num [chartA,chartB,commonA,commonB,affineA,affineB,
    offset,rowVariance,axisValue,vVal,muVal,qVal] at e ⊢
  linarith

theorem coexist_pair {c : ℝ} (hc : Cut (3/5) (9/10) c) :
    1/40 < c ∧ Coexistence ⟨3/5,9/10,c⟩ ∧ Cut (3/5) (10/9) (c*10/9) ∧
      Coexistence ⟨3/5,10/9,c*10/9⟩ := by
  have h : RayDomain (3/5) (9/10) := by norm_num [RayDomain]
  have hc' : 1/40 < c := (hc.2 _ (by norm_num)).mp
    ⟨by norm_num,⟨9/10,-7/10,9/100,3/20⟩,by linarith only [coexist_trial]⟩
  have hp : 0 < c := by linarith
  have hco := forced_coexistence h hc hp (by norm_num)
    (by norm_num [qVal,vVal,muVal]; linarith)
  have hdual := reciprocal_coexist ⟨h,hp⟩ hco
  refine ⟨hc',hco,?_⟩
  rw [show (10/9:ℝ) = 1/(9/10) by norm_num,show c*10/9 = c/(9/10) by ring]
  exact ⟨cut_swap h hc,hdual⟩

#print axioms reciprocal_winner
#print axioms reciprocal_fibre
#print axioms reciprocal_count
#print axioms reciprocal_minimum
#print axioms reciprocal_coexist
#print axioms coexist_trial
#print axioms coexist_pair

end
end MaisO51
