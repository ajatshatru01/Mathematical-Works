import MaisO51.HalfRoot

namespace MaisO51
noncomputable section
open Set

theorem half_score_best {h x : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (he : halfP h = 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hne : x ≠ h) : halfScore x < halfScore h := by
  have cont : ContinuousOn halfScore (Icc (0:ℝ) 1) :=
    fun _ ht => (half_score_deriv ht).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with h'|h'
  · have sub : Icc (0:ℝ) h ⊆ Icc 0 1 := Icc_subset_Icc_right hh.2
    have hm : StrictMonoOn halfScore (Icc (0:ℝ) h) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cont.mono sub)
      intro t ht
      rw [interior_Icc] at ht
      have hmem := sub (Ioo_subset_Icc_self ht)
      have hn := half_increasing hmem hh ht.2
      rw [he] at hn
      rw [(half_score_deriv hmem).deriv]
      obtain ⟨hu,hv⟩ := half_positive hmem
      exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) hv) hn)
        (sq_pos_of_pos hu)
    exact hm ⟨hx.1,h'.le⟩ ⟨hh.1,le_rfl⟩ h'
  · have sub : Icc h (1:ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left hh.1
    have hm : StrictAntiOn halfScore (Icc h (1:ℝ)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont.mono sub)
      intro t ht
      rw [interior_Icc] at ht
      have hmem := sub (Ioo_subset_Icc_self ht)
      have hn := half_increasing hh hmem ht.1
      rw [he] at hn
      rw [(half_score_deriv hmem).deriv]
      obtain ⟨hu,hv⟩ := half_positive hmem
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) hv) hn) (sq_pos_of_pos hu)
    exact hm ⟨le_rfl,hh.2⟩ ⟨h'.le,hx.2⟩ h'

def halfScale (x : ℝ) := halfV x / (2*halfU x)

theorem half_square {x r : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hr : 0 < r) :
    loss ⟨1/2,1,1/100⟩ (halfPoint r x) =
      1/3 - halfScore x/2400 + halfU x*(r-halfScale x)^2/600 := by
  rw [half_family hr hx.1 hx.2,halfScale,halfScore]
  have hu := (half_positive hx).1
  field_simp
  ring

theorem half_symmetric_optimum {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (he : halfP h = 0)
    {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0:ℝ) 1) :
    loss ⟨1/2,1,1/100⟩ (halfPoint r x) ≤ 1/3-halfScore h/2400 ↔
      x = h ∧ r = halfScale h := by
  rw [half_square hx hr]
  have hu := (half_positive hx).1
  by_cases hn : x = h
  · subst x
    simp only [true_and,le_refl,add_le_iff_nonpos_right]
    constructor
    · intro hl
      by_contra h
      exact (not_lt.mpr hl) (div_pos (mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) (by norm_num))
    · rintro rfl
      simp
  · have hlt := half_score_best hh he hx hn
    have hp := mul_nonneg hu.le (sq_nonneg (r-halfScale x))
    simp only [hn,false_and,iff_false]
    linarith

theorem half_candidate_value {h : ℝ} (hh : h ∈ Ioo (18/100:ℝ) (19/100))
    (he : halfP h = 0) :
    0 < halfScale h ∧
    loss ⟨1/2,1,1/100⟩ (halfPoint (halfScale h) h) = 1/3-halfScore h/2400 ∧
    1/3-halfScore h/2400 < 91/1000 := by
  have hx : h ∈ Icc (0:ℝ) 1 := ⟨by linarith [hh.1],by linarith [hh.2]⟩
  obtain ⟨hu,hv⟩ := half_positive hx
  have hr : 0 < halfScale h := div_pos hv (by positivity)
  refine ⟨hr,by rw [half_square hx hr]; ring,?_⟩
  have hle : halfScore (19/100) < halfScore h :=
    half_score_best hx he (by norm_num) hh.2.ne'
  norm_num [halfScore,halfU,halfV] at hle ⊢
  linarith

#print axioms half_score_best
#print axioms halfScale
#print axioms half_square
#print axioms half_symmetric_optimum
#print axioms half_candidate_value

end
end MaisO51
