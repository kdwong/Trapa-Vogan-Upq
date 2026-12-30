import AlgebraicFPP.UnitaryTangentCurves
import ClassicalFPP.UnitaryBlockInduction

/-! Every block-diagonal matrix is a compact tangent. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open UnitarySection
open scoped ContDiff Manifold Matrix.Norms.Operator

theorem compact_tangent (C : UnitaryMatrixCoordinates F)
    (X : Matrix (Fin p) (Fin p) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ) :
    ∃ D, C.lie (P.inclusion D) = unitaryBlockDiagonal X Y := by
  let ε : ℝ → (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ := fun t ↦
    unitaryCompactMatrixPoint C.compact (expCurve X t, expCurve Y t)
  have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
    unitaryCompactMatrixPoint_curve_differentiable C.compact _ _
      (expCurve_smooth X) (expCurve_smooth Y)
  have h0 : ε 0 = (1 : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)).ofConv := by
    dsimp only [ε]
    rw [expCurve_zero,expCurve_zero,unitaryCompactMatrixPoint_one]
  refine ⟨coordinateCurveTangent ε hd h0,?_⟩
  rw [C.inclusion]
  apply congrArg₂ (unitaryBlockDiagonal (p := p) (q := q))
  · apply Matrix.ext
    intro i j
    have he : HasDerivAt (fun t : ℝ ↦ (expCurve X t).val i j)
        (tangentFunctional (ℂ ⊗[ℝ] A) (coordinateCurveTangent ε hd h0)
          (C.compact.topEntry i j)) 0 := by
      simpa only [ε,unitaryCompactMatrixPoint_top] using
        coordinateCurveTangent_hasDerivAt ε hd h0 (C.compact.topEntry i j)
    exact he.unique (expCurve_entry_derivative X i j)
  · apply Matrix.ext
    intro i j
    have he : HasDerivAt (fun t : ℝ ↦ (expCurve Y t).val i j)
        (tangentFunctional (ℂ ⊗[ℝ] A) (coordinateCurveTangent ε hd h0)
          (C.compact.bottomEntry i j)) 0 := by
      simpa only [ε,unitaryCompactMatrixPoint_bottom] using
        coordinateCurveTangent_hasDerivAt ε hd h0 (C.compact.bottomEntry i j)
    exact he.unique (expCurve_entry_derivative Y i j)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
