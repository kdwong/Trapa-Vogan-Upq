import ClassicalFPP.SectionFiveMinusculeCartan

/-! Opposite symplectic root subalgebras, by the existing real involution and scalar extension. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "h" => minusculeCartan (I := I)

def minusculeOpposite : g ≃ₗ⁅ℂ⁆ g :=
  SectionFour.symplecticComplexification.symm.trans
    ((complexificationLieEquiv (symplecticNegativeTranspose (ι := I))).trans
      SectionFour.symplecticComplexification)

theorem minusculeOpposite_apply (X : g) : (minusculeOpposite X).val = -X.val.transpose := by
  simpa only [minusculeOpposite, LieEquiv.trans_apply, LieEquiv.apply_symm_apply] using
    SectionFour.symplecticComplexification_theta symplecticNegativeTranspose (fun _ ↦ rfl)
      (SectionFour.symplecticComplexification.symm X)

theorem minusculeOpposite_involutive : Function.Involutive (minusculeOpposite (I := I)) := by
  intro X
  apply Subtype.ext
  simp only [minusculeOpposite_apply, Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg]

theorem minusculeOpposite_cartan (Y : h) : minusculeOpposite (Y : g) = -(Y : g) := by
  apply Subtype.ext
  rw [minusculeOpposite_apply]
  exact congrArg Neg.neg ((minusculeCartan_mem_iff _).mp Y.property).isSymm

theorem minusculeOpposite_rootSpace (α : Module.Dual ℂ h) (X : g)
    (hX : X ∈ rootSpace h (α : h → ℂ)) :
    minusculeOpposite X ∈ rootSpace h ((-α : Module.Dual ℂ h) : h → ℂ) := by
  apply weightSpace_le_genWeightSpace
  apply (mem_weightSpace _ _).mpr
  intro Y
  change ⁅(Y : g), minusculeOpposite X⁆ = (-α Y) • minusculeOpposite X
  have he := congrArg minusculeOpposite (IsKilling.lie_eq_smul_of_mem_rootSpace hX Y)
  change minusculeOpposite ⁅(Y : g), X⁆ = minusculeOpposite (α Y • X) at he
  rw [minusculeOpposite.map_lie, map_smul, minusculeOpposite_cartan, neg_lie] at he
  simpa only [neg_neg, neg_smul, LinearMap.neg_apply] using congrArg Neg.neg he

theorem minusculeOpposite_positive (H : h) (X : g)
    (hX : X ∈ positiveRootSubalgebra h H) :
    minusculeOpposite X ∈ positiveRootSubalgebra h (-H) := by
  let S := (positiveRootSubalgebra h (-H)).toSubmodule.comap minusculeOpposite.toLinearMap
  have hs : (positiveRootSubalgebra h H).toSubmodule ≤ S := by
    change (⨆ α : Module.Dual ℂ h, ⨆ (_ : 0 < (α H).re),
      rootSpace h (α : h → ℂ)).toSubmodule ≤ S
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    intro Z hZ
    change minusculeOpposite Z ∈ positiveRootSubalgebra h (-H)
    apply LieSubmodule.mem_iSup_of_mem (-α)
    apply LieSubmodule.mem_iSup_of_mem (show 0 < ((-α) (-H)).re by simpa using hα)
    exact minusculeOpposite_rootSpace α Z hZ
  exact hs hX

theorem minusculeOpposite_map_positive (H : h) :
    (positiveRootSubalgebra h H).map minusculeOpposite.toLieHom = positiveRootSubalgebra h (-H) := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact minusculeOpposite_positive H X hX
  · intro X hX
    refine ⟨minusculeOpposite X, ?_, minusculeOpposite_involutive X⟩
    change minusculeOpposite X ∈ positiveRootSubalgebra h H
    simpa only [neg_neg] using minusculeOpposite_positive (-H) X hX

def minusculeOppositePositive (H : h) :
    positiveRootSubalgebra h H ≃ₗ⁅ℂ⁆ positiveRootSubalgebra h (-H) :=
  minusculeOpposite.ofSubalgebras _ _ (minusculeOpposite_map_positive H)

end ClassicalFPP.SectionFive
