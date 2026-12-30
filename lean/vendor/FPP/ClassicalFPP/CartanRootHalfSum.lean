import ClassicalFPP.CompactBottomCartan

/-! The half-sum of a prescribed set of Cartan roots, with its
restriction to the compact Cartan. -/

noncomputable section
open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct BigOperators
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

section Cartan
variable {M : Type*} [LieRing M] [LieAlgebra ℂ M] [FiniteDimensional ℂ M]
  (h : LieSubalgebra ℂ M) [h.IsCartanSubalgebra]

/-- Half the sum of the roots satisfying the given predicate. -/
def cartanRootHalfSum (positive : h.root → Prop) : Module.Dual ℂ h :=
  (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter positive, α.val.toLinear

end Cartan

section Restriction
universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q)

theorem bottomLayer_rho_all_eq_full_restriction :
    C.rho (fun _ ↦ True) = (cartanRootHalfSum Q.C.h Q.C.rootBase.IsPos).comp C.includeCompact := by
  ext T
  simp only [BottomLayerCartan.rho, cartanRootHalfSum, true_and,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, BottomLayerCartan.root]
  rfl

end Restriction

end ClassicalFPP.SectionSix
