import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem complexified_fixed {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) {X : ℂ ⊗[ℝ] L}
    (hX : X ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ)) :
    complexificationLieEquiv θ X = X := by
  obtain ⟨z, rfl⟩ := hX
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change a ⊗ₜ[ℝ] θ x.val = a ⊗ₜ[ℝ] x.val
    rw [(mem_fixedLieSubalgebra θ _).mp x.property]
  | add z w hz hw => simpa only [map_add, hz, hw]

private theorem complexified_negative {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) {X : ℂ ⊗[ℝ] L}
    (hX : X ∈ (Module.End.eigenspace θ.toLinearMap (-1)).baseChange ℂ) :
    complexificationLieEquiv θ X = -X := by
  rw [Submodule.baseChange_eq_span] at hX
  refine Submodule.span_induction (p := fun z _ ↦ complexificationLieEquiv θ z = -z)
    ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨x, hx, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℝ] θ x = -((1 : ℂ) ⊗ₜ[ℝ] x)
    have h := Module.End.mem_eigenspace_iff.mp hx
    change θ x = (-1 : ℝ) • x at h
    rw [h, neg_one_smul, TensorProduct.tmul_neg]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, neg_add]
  · intro a x _ hx
    rw [map_smul, hx, smul_neg]

/-- The complexification of the real fixed subalgebra is the full fixed
subalgebra of the complexified involution. No Cartan pair is assumed. -/
theorem complexified_fixed_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : Function.Involutive θ) (X : ℂ ⊗[ℝ] L) :
    X ∈ complexifiedLieSubalgebra (fixedLieSubalgebra θ) ↔
      complexificationLieEquiv θ X = X := by
  constructor
  · exact complexified_fixed θ
  · intro h
    have hc := (isCompl_complexified_cartan_eigenspaces θ hθ).symm
    have hs : X ∈ (complexifiedLieSubalgebra (fixedLieSubalgebra θ)).toSubmodule ⊔
        (Module.End.eigenspace θ.toLinearMap (-1)).baseChange ℂ := by
      rw [hc.sup_eq_top]
      trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
    rw [map_add, complexified_fixed θ ha, complexified_negative θ hb] at h
    have he : -b = b := add_left_cancel h
    have hz : (2 : ℂ) • b = 0 := calc
      _ = b + b := two_smul _ _
      _ = -b + b := congrArg (· + b) he.symm
      _ = 0 := neg_add_cancel _
    have hb₀ : b = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    change a + b ∈ (complexifiedLieSubalgebra (fixedLieSubalgebra θ)).toSubmodule
    simpa only [hb₀, add_zero] using ha

end ClassicalFPP.SectionFour
