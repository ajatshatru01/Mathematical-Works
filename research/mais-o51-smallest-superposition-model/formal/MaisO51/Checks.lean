import MaisO51.Targets

/-! Kernel-checked specification tests. None supposes the master statement. -/
namespace MaisO51
open MeasureTheory
noncomputable section

theorem objective_expansion (p : Parameters) (z : Config) :
    loss p z =
      (∫ xy : ℝ × ℝ,
        ((xy.1 - max (z.w₁^2 * xy.1 + z.w₁*z.w₂*xy.2 + z.b₁) 0)^2 +
        p.I * (xy.2 - max (z.w₁*z.w₂*xy.1 + z.w₂^2 * xy.2 + z.b₂) 0)^2)
        ∂((inputLaw p.S).prod (inputLaw p.S))) + 2*p.lam*z.w₁^2*z.w₂^2 := by
  rfl

theorem rejects_zero_penalty (S I : ℝ) : ¬ Admissible ⟨S,I,0⟩ := by
  intro h
  exact (lt_irrefl (0 : ℝ)) h.2

theorem domain_edges (I l : ℝ) :
    ¬ Admissible ⟨0,I,l⟩ ∧ ¬ Admissible ⟨1,I,l⟩ ∧ ¬ Admissible ⟨1/2,0,l⟩ := by
  simp [Admissible, RayDomain]

theorem unrestricted_bias_example :
    Admissible ⟨1/2,1,1/100⟩ ∧ ¬ Axis ⟨1,1,-3,7⟩ := by
  norm_num [Admissible, RayDomain, Axis]

theorem flip_twice (z : Config) : flipWeights (flipWeights z) = z := by
  cases z
  simp [flipWeights]

theorem orbit_equivalence : Equivalence SameOrbit := by
  constructor
  · intro x
    exact Or.inl rfl
  · intro x y h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (flip_twice x).symm
  · intro x y z h₁ h₂
    rcases h₁ with rfl | rfl
    · exact h₂
    · rcases h₂ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (flip_twice x)

theorem swap_is_separate :
    ¬ SameOrbit ⟨1,-2,0,0⟩ (exchangeFeatures ⟨1,-2,0,0⟩) := by
  rintro (h | h) <;> have e := congrArg Config.w₁ h <;>
    norm_num [exchangeFeatures, flipWeights] at e

theorem bias_is_retained :
    ¬ SameOrbit ⟨1,-2,0,0⟩ ⟨-1,2,1,0⟩ := by
  rintro (h | h) <;> have e := congrArg Config.b₁ h <;> norm_num [flipWeights] at e

theorem axes_at_equal_importance (S : ℝ) :
    axisFamily S 1 ⟨1,0,0,muVal S⟩ ∧ axisFamily S 1 ⟨0,-1,muVal S,0⟩ := by
  constructor
  · exact Or.inl ⟨le_refl _, Or.inl rfl⟩
  · exact Or.inr ⟨le_refl _, Or.inr (by simp [flipWeights])⟩

theorem seam_convention :
    activeCorner ⟨1,-1,1,0⟩ false 2 = true ∧
    (label ⟨1,-1,1,0⟩).signs false 2 = 1 ∧
    (label ⟨1,-1,1,0⟩).order = 1 := by
  norm_num [activeCorner, label, signCode, corner]

theorem no_improvement_cut (S I : ℝ) :
    Cut S I 0 ↔ ∀ l : ℝ, 0 < l → ¬ Improves S I l := by
  constructor
  · intro h l hl hi
    exact (not_lt_of_ge hl.le) ((h.2 l hl).mp hi)
  · intro h
    exact ⟨le_refl _, fun l hl => iff_of_false (h l hl) (not_lt_of_ge hl.le)⟩

theorem cut_unique {S I c d : ℝ} (hc : Cut S I c) (hd : Cut S I d) : c = d := by
  have bound : ∀ a b, Cut S I a → Cut S I b → a ≤ b := by
    intro a b ha hb
    by_contra! h
    have h₀ := hb.1
    have h₁ : 0 < (a+b)/2 := by linarith
    have h₂ := (hb.2 _ h₁).mp ((ha.2 _ h₁).mpr (by linarith))
    linarith
  exact le_antisymm (bound c d hc hd) (bound d c hd hc)

theorem code_unambiguous {c : AlgCode} {x y : ℝ}
    (hx : Represents c x) (hy : Represents c y) : x = y :=
  hy.2 x hx.1

theorem zero_polynomial_rejected :
    ¬ Represents ([], ((0,1),0), ((1,0),0)) 0 := by
  intro h
  have e := h.2 (1/2) (by norm_num [rootOf, ratReal, intReal])
  norm_num at e

theorem no_negative_ray_samples (cs : List ℝ) (l : ℝ) :
    (0 : ℝ) ∉ sector cs l := by
  intro h
  exact (lt_irrefl (0 : ℝ)) h.1

end
end MaisO51
