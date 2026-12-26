import MaisO51.GcdPivots

namespace MaisO51
noncomputable section
open Polynomial

variable {K : Type} [Field K] {f g : K[X]} {j n m : ℕ}

abbrev PivotIndex (n m : ℕ) := Fin n ⊕ Fin m

def pivotBasis (K : Type) [Field K] (n m : ℕ) :
    (PivotIndex n m → K) ≃ₗ[K] ↥(degreeLT K n) × ↥(degreeLT K m) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ K K).trans
    ((degreeLTEquiv K n).symm.prodCongr (degreeLTEquiv K m).symm)

def pivotRows (f g : K[X]) (j n m : ℕ) :
    (↥(degreeLT K n) × ↥(degreeLT K m)) →ₗ[K] (PivotIndex n m → K) where
  toFun z i := (z.1.val*f + z.2.val*g).coeff (j + (finSumFinEquiv i).val)
  map_add' := by
    intro a b
    ext i
    simp [add_mul,coeff_add]
    ring
  map_smul' := by
    intro c a
    ext i
    simp [smul_mul_assoc,coeff_add,coeff_smul,mul_add]

def pivotDet (f g : K[X]) (j : ℕ) : K :=
  let n := g.natDegree-j
  let m := f.natDegree-j
  (LinearMap.toMatrix' ((pivotRows f g j n m).comp (pivotBasis K n m).toLinearMap)).det

theorem pivot_kernel (z : ↥(degreeLT K n) × ↥(degreeLT K m))
    (hn : g.natDegree ≤ j+n) (hm : f.natDegree ≤ j+m) :
    pivotRows f g j n m z = 0 ↔ Short (z.1.val*f + z.2.val*g) j := by
  have aux (u v : K[X]) (a b : ℕ) (hu : Short u a) (hv : v.natDegree ≤ j+b)
      (he : a+b = n+m) : Short (u*v) (j+(n+m)) := by
    by_cases h : u*v = 0
    · rw [h]; exact (degree_lt_iff_coeff_zero _ _).mpr (by simp)
    have h' := (short_of_ne (left_ne_zero_of_mul h)).mp hu
    exact (short_of_ne h).mpr (lt_of_le_of_lt natDegree_mul_le (by omega))
  have hs : Short (z.1.val*f + z.2.val*g) (j+(n+m)) :=
    degree_add_le _ _ |>.trans_lt (max_lt
      (aux _ _ n m (mem_degreeLT.mp z.1.property) hm rfl)
      (aux _ _ m n (mem_degreeLT.mp z.2.property) hn (Nat.add_comm _ _)))
  rw [Short, degree_lt_iff_coeff_zero]
  constructor
  · intro h k hk
    by_cases h' : j+(n+m) ≤ k
    · exact (degree_lt_iff_coeff_zero _ _).mp hs k h'
    obtain ⟨i,hi⟩ := finSumFinEquiv.surjective (⟨k-j,by omega⟩ : Fin (n+m))
    have he := congrFun h i
    change (z.1.val*f + z.2.val*g).coeff (j + (finSumFinEquiv i).val) = 0 at he
    rwa [hi,show j+(⟨k-j,by omega⟩ : Fin (n+m)).val = k by simp [Nat.add_sub_of_le hk]] at he
  · intro h
    funext i
    exact h (j+(finSumFinEquiv i).val) (Nat.le_add_right _ _)

theorem pivot_determinant (f g : K[X]) (j : ℕ) :
    pivotDet f g j ≠ 0 ↔ PivotRegular f g j := by
  let n := g.natDegree-j
  let m := f.natDegree-j
  let e := pivotBasis K n m
  let L := pivotRows f g j n m
  have hk (z) := pivot_kernel (f:=f) (g:=g) (j:=j) (n:=n) (m:=m) z
    (by unfold n; omega) (by unfold m; omega)
  change (LinearMap.toMatrix' (L.comp e.toLinearMap)).det ≠ 0 ↔ _
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Matrix.toLin' (LinearMap.toMatrix' (L.comp e.toLinearMap))) ↔ _
  rw [Matrix.toLin'_toMatrix', ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h u v hu hv hh
    let z : ↥(degreeLT K n) × ↥(degreeLT K m) :=
      (⟨u,mem_degreeLT.mpr hu⟩,⟨v,mem_degreeLT.mpr hv⟩)
    obtain ⟨w,hw⟩ := e.surjective z
    have hz : z = 0 := by
      have h' : L (e w) = 0 := by rw [hw]; exact (hk z).mpr hh
      rw [← hw,h w h',map_zero]
    exact ⟨congrArg (fun t => t.1.val) hz,congrArg (fun t => t.2.val) hz⟩
  · intro h w hw
    obtain ⟨hu,hv⟩ := h _ _ (mem_degreeLT.mp (e w).1.property)
      (mem_degreeLT.mp (e w).2.property) ((hk (e w)).mp hw)
    apply e.injective
    rw [map_zero]
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

#print axioms PivotIndex
#print axioms pivotBasis
#print axioms pivotRows
#print axioms pivotDet
#print axioms pivot_kernel
#print axioms pivot_determinant

end
end MaisO51
