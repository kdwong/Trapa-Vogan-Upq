import ClassicalFPP.SectionFourOriginalGradedProjection

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱

/-- The original bracket action of the nonnegative parabolic on its
positive radical. -/
def originalGradedRadicalAction (c : Fin n → ℝ) :
    originalGradedParabolic n c →ₗ⁅ℂ⁆ Module.End ℂ (originalGradedRadical n c) where
  toFun Y :=
    { toFun := fun v ↦ ⟨⁅(Y : g), (v : g)⁆,
        originalGradedParabolic_lie_radical n c Y.property v.property⟩
      map_add' := fun v w ↦ Subtype.ext (lie_add (Y : g) (v : g) (w : g))
      map_smul' := fun z v ↦ Subtype.ext (lie_smul z (Y : g) (v : g)) }
  map_add' Y Z := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (add_lie (Y : g) (Z : g) (v : g))
  map_smul' z Y := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (smul_lie z (Y : g) (v : g))
  map_lie' := by
    intro Y Z
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ⁅⁅(Y : g), (Z : g)⁆, (v : g)⁆ =
      ⁅(Y : g), ⁅(Z : g), (v : g)⁆⁆ - ⁅(Z : g), ⁅(Y : g), (v : g)⁆⁆
    rw [leibniz_lie, add_sub_cancel_right]

theorem originalGradedRadicalAction_lie (c : Fin n → ℝ)
    (Y : originalGradedParabolic n c) (v : originalGradedRadical n c) :
    (originalGradedRadicalAction n c Y v : g) = ⁅(Y : g), (v : g)⁆ := rfl

private def fullCartanModuleMap (f : g ≃ₗ⁅ℂ⁆ g) (hf : ∀ T : 𝔱, f T.val = T.val) :
    g →ₗ⁅ℂ,𝔱⁆ g where
  toLinearMap := f.toLinearMap
  map_lie' := by
    intro T X
    change f ⁅T.val, X⁆ = ⁅T.val, f X⁆
    rw [f.map_lie, hf T]

private theorem full_root_sum_preserved (p : W → Prop) (f : g ≃ₗ⁅ℂ⁆ g)
    (hf : ∀ T : 𝔱, f T.val = T.val) {X : g}
    (hX : X ∈ ⨆ χ : W, ⨆ (_ : p χ), rootSpace (𝔱) (χ : 𝔱 → ℂ)) :
    f X ∈ ⨆ χ : W, ⨆ (_ : p χ), rootSpace (𝔱) (χ : 𝔱 → ℂ) := by
  let F := fullCartanModuleMap n f hf
  induction hX using LieSubmodule.iSup_induction' with
  | zero => simp
  | add X Y _ _ hX hY => simpa only [map_add] using add_mem hX hY
  | mem χ X hX =>
    by_cases hχ : p χ
    · have hxr : X ∈ rootSpace (𝔱) (χ : 𝔱 → ℂ) := by simpa [hχ] using hX
      have hfr : f X ∈ rootSpace (𝔱) (χ : 𝔱 → ℂ) := by
        change F X ∈ genWeightSpace g (χ : 𝔱 → ℂ)
        exact (LieModule.map_genWeightSpace_le F) (LieSubmodule.mem_map_of_mem hxr)
      exact LieSubmodule.mem_iSup_of_mem χ (LieSubmodule.mem_iSup_of_mem hχ hfr)
    · have hx0 : X = 0 := by simpa [hχ] using hX
      simp [hx0]

/-- Every Lie automorphism fixing the actual full Cartan preserves the
actual nonnegative graded parabolic. -/
theorem originalGradedParabolic_preserved (c : Fin n → ℝ) (f : g ≃ₗ⁅ℂ⁆ g)
    (hf : ∀ T : 𝔱, f T.val = T.val) {X : g} (hX : X ∈ originalGradedParabolic n c) :
    f X ∈ originalGradedParabolic n c :=
  full_root_sum_preserved n
    (fun χ : W ↦ 0 ≤ (χ (originalNativeFullCartanParameter n c)).re) f hf hX

theorem originalGradedParabolic_theta_stable (c : Fin n → ℝ) (X : g) :
    (P).theta.toLinearMap.baseChange ℂ X ∈ originalGradedParabolic n c ↔
      X ∈ originalGradedParabolic n c := by
  let f := complexificationLieEquiv (P).theta
  have hf (T : 𝔱) : f T.val = T.val := originalNativeFullCartan_theta_fixed n T
  have hi (T : 𝔱) : f.symm T.val = T.val :=
    f.injective ((f.apply_symm_apply T.val).trans (hf T).symm)
  change f X ∈ originalGradedParabolic n c ↔ X ∈ originalGradedParabolic n c
  constructor
  · intro hX
    have hx := originalGradedParabolic_preserved n c f.symm hi hX
    simpa only [f.symm_apply_apply] using hx
  · exact originalGradedParabolic_preserved n c f hf

/-- A nonzero original grading has an actual negative long root. -/
theorem originalFullGrading_exists_negative_root (c : Fin n → ℝ) (hc : c ≠ 0) :
    ∃ α : (𝔱).root, (α.1 (originalNativeFullCartanParameter n c)).re < 0 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! he
    exact hc (funext he)
  by_cases hneg : c i < 0
  · obtain ⟨α, he⟩ := exists_originalNativeFull_root_of_pair n
      (Sum.inl i) (Sum.inr i) (by simp)
    refine ⟨α, ?_⟩
    change ((α.1.toLinear : W) (originalNativeFullCartanParameter n c)).re < 0
    rw [he, originalFullRootFunctional_real_evaluation]
    change c i - -c i < 0
    linarith
  · have hpos : 0 < c i := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hi)
    obtain ⟨α, he⟩ := exists_originalNativeFull_root_of_pair n
      (Sum.inr i) (Sum.inl i) (by simp)
    refine ⟨α, ?_⟩
    change ((α.1.toLinear : W) (originalNativeFullCartanParameter n c)).re < 0
    rw [he, originalFullRootFunctional_real_evaluation]
    change -c i - c i < 0
    linarith

/-- The original graded Lie parabolic is proper whenever the grading
is nonzero; singular and zero root values are retained. -/
theorem originalGradedParabolic_proper (c : Fin n → ℝ) (hc : c ≠ 0) :
    originalGradedParabolic n c ≠ ⊤ := by
  obtain ⟨α, hα⟩ := originalFullGrading_exists_negative_root n c hc
  have hnb : genWeightSpace g (α.1 : 𝔱 → ℂ) ≠ ⊥ := α.1.genWeightSpace_ne_bot
  obtain ⟨X, hX, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (genWeightSpace g (α.1 : 𝔱 → ℂ)).toSubmodule ≠ ⊥ from fun he ↦
      hnb (LieSubmodule.toSubmodule_injective he))
  have hpos : 0 < ((α.1.toLinear : W) (-originalNativeFullCartanParameter n c)).re := by
    rw [map_neg, Complex.neg_re]
    exact neg_pos.mpr hα
  have hXopp : X ∈ positiveRootSubalgebra (𝔱) (-originalNativeFullCartanParameter n c) :=
    LieSubmodule.mem_iSup_of_mem (α.1.toLinear : W)
      (LieSubmodule.mem_iSup_of_mem hpos hX)
  have hdisj : Disjoint (originalGradedParabolic n c).toSubmodule
      (positiveRootSubalgebra (𝔱) (-originalNativeFullCartanParameter n c)).toSubmodule := by
    simpa only [originalGradedParabolic, neg_neg] using
      (isCompl_positive_nonpositive_rootSubalgebra (𝔱)
        (-originalNativeFullCartanParameter n c)).disjoint.symm
  intro htop
  have hXq : X ∈ originalGradedParabolic n c := by rw [htop]; trivial
  exact hx (Submodule.disjoint_def.mp hdisj X hXq hXopp)

end ClassicalFPP.SectionFour
