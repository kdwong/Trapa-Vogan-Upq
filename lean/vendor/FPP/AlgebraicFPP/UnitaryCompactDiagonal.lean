import ClassicalFPP.SectionFourUnitaryHighestDifferential
import ClassicalFPP.UnitaryBlockInduction

/-! Diagonal tangents of the ordinary compact unitary factor. -/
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

open scoped ContDiff Manifold Matrix.Norms.Operator

/-- An arbitrary diagonal matrix is the image of a compact tangent. -/
theorem compact_diagonal (C : UnitaryMatrixCoordinates F) (a : Fin (p + q) → ℂ) :
    ∃ T, C.lie (P.inclusion T) = diagonal a := by
  let e : (Fin p ⊕ Fin q) ≃ Fin (p + q) := finSumFinEquiv
  let x : Fin p → ℂ := fun i ↦ a (e (.inl i))
  let y : Fin q → ℂ := fun j ↦ a (e (.inr j))
  let ε : ℝ → (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ := fun t ↦
    unitaryCompactMatrixPoint C.compact (compactDiagonalCurve x t,compactDiagonalCurve y t)
  have hd : ∀ z, DifferentiableAt ℝ (fun t ↦ ε t z) 0 :=
    unitaryCompactMatrixPoint_curve_differentiable C.compact _ _
      (compactDiagonalCurve_smooth x) (compactDiagonalCurve_smooth y)
  have h0 : ε 0 = (1 : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)).ofConv := by
    dsimp only [ε]
    rw [compactDiagonalCurve_zero,compactDiagonalCurve_zero,unitaryCompactMatrixPoint_one]
  let T := coordinateCurveTangent ε hd h0
  have hx (i j : Fin p) :
      tangentFunctional (ℂ ⊗[ℝ] A) T (C.compact.topEntry i j) = diagonal x i j := by
    have he : HasDerivAt (fun t : ℝ ↦ (compactDiagonalCurve x t).val i j)
        (tangentFunctional (ℂ ⊗[ℝ] A) T (C.compact.topEntry i j)) 0 := by
      simpa only [ε,unitaryCompactMatrixPoint_top] using
        coordinateCurveTangent_hasDerivAt ε hd h0 (C.compact.topEntry i j)
    exact he.unique (compactDiagonalCurve_entry_derivative x i j)
  have hy (i j : Fin q) :
      tangentFunctional (ℂ ⊗[ℝ] A) T (C.compact.bottomEntry i j) = diagonal y i j := by
    have he : HasDerivAt (fun t : ℝ ↦ (compactDiagonalCurve y t).val i j)
        (tangentFunctional (ℂ ⊗[ℝ] A) T (C.compact.bottomEntry i j)) 0 := by
      simpa only [ε,unitaryCompactMatrixPoint_bottom] using
        coordinateCurveTangent_hasDerivAt ε hd h0 (C.compact.bottomEntry i j)
    exact he.unique (compactDiagonalCurve_entry_derivative y i j)
  refine ⟨T,?_⟩
  rw [C.inclusion]
  simp_rw [hx,hy]
  refine Matrix.ext fun i j ↦ ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Matrix.diagonal_apply, e.injective.eq_iff]
  cases i <;> cases j <;> simp [unitaryBlockDiagonal,x,y,e,Matrix.diagonal_apply]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
