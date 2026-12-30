import AlgebraicFPP.UnitaryCompactTangent
import AlgebraicFPP.UnitaryBlockDiagonal
import AlgebraicFPP.UnitaryRowSupport
import AlgebraicFPP.UnitaryBlockFibre

/-! The full compact Lie algebra in each summand of the inducing Levi. -/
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

open UnitarySection PolarRestriction

/-- The compact Lie algebra of the inducing pair is exactly the
intersection of the Levi with the two compact diagonal blocks. -/
theorem compact_levi (X : Q.levi) :
    (∃ D, Q.leviPair.inclusion D = X) ↔ C.lie X.val ∈ UnitarySection.compact (UnitarySection.row p q) := by
  rw [compact_iff]
  constructor
  · rintro ⟨T,rfl⟩
    obtain ⟨j,_,hj⟩ := Q.ambient_restriction.1
    change ∃ a b, C.lie ((Q.levi.incl.comp Q.leviPair.inclusion) T) = unitaryBlockDiagonal a b
    rw [Q.levi_inclusion.1,← hj,LieHom.comp_apply,C.inclusion]
    exact ⟨_,_,rfl⟩
  rintro ⟨a,b,he⟩
  obtain ⟨H,hH⟩ := compact_tangent C a b
  have heq : P.inclusion H = X.val := C.lie.injective (hH.trans he.symm)
  obtain ⟨T,hT⟩ := (Q.compact_block H).mpr (by rw [heq]; exact X.property)
  refine ⟨T,Subtype.ext ?_⟩
  change (Q.levi.incl.comp Q.leviPair.inclusion) T = X.val
  rw [Q.levi_inclusion.1]
  exact hT.trans heq

variable {J : Type} [Fintype J] {x : ℝ} (e : J ≃ {i // blockHeight d i = x})

/-- Projecting the compact Lie algebra to one summand gives precisely
the block-diagonal algebra for the restricted signature. -/
theorem compact_project (Y : Matrix J J ℂ) :
    Y ∈ (UnitarySection.compact (fun j ↦ UnitarySection.row p q (e j).val)).incl.range ↔
      ∃ T, Q.blockRealization.project e (Q.leviPair.inclusion T) = Y := by
  constructor
  · rintro ⟨Z,rfl⟩
    have hm : C.lie (Q.blockRealization.inclusion e Z.val).val ∈ UnitarySection.compact (UnitarySection.row p q) := by
      change Q.blockRealization.matrix (Q.blockRealization.inclusion e Z.val) ∈ _
      rw [Q.blockRealization.matrix_inclusion]
      exact extend_compact e Z.property
    obtain ⟨T,hT⟩ := (Q.compact_levi _).mpr hm
    exact ⟨T,by rw [hT,Q.blockRealization.project_inclusion]; rfl⟩
  rintro ⟨T,rfl⟩
  have hm := (Q.compact_levi _).mp ⟨T,rfl⟩
  exact ⟨⟨_,restrict_compact e hm⟩,rfl⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
