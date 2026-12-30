import AlgebraicFPP.UnitaryCompactDiagonal
import ClassicalFPP.SectionSixBorelCharacterTangent
import ClassicalFPP.BlockTangentComplement

/-! The compact diagonal torus of the block Levi. -/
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

open private ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent
  from ClassicalFPP.SectionSixBorelCharacterTangent

/-- The Lie algebra of the compact block subgroup consists of the
ambient compact tangent vectors on the block diagonal. -/
theorem compact_block (H : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) :
    P.inclusion H ∈ LinearMap.range Q.ambientPair.inclusion.toLinearMap ↔
      P.inclusion H ∈ Q.levi := by
  constructor
  · rintro ⟨z,hz⟩
    rw [← hz]
    change Q.ambientPair.inclusion z ∈ Q.levi
    rw [← Q.levi_inclusion.1,LieHom.comp_apply]
    exact (Q.leviPair.inclusion z).property
  intro hH
  let ι := {u : Fin (p+q) × Fin (p+q) //
    d.coordinateBlock u.1 ≠ d.coordinateBlock u.2}
  let f : ι → ℂ ⊗[ℝ] A := fun u ↦ C.compactCoordinateMatrix u.val.1 u.val.2
  have hker : RingHom.ker Q.restriction.toAlgHom.toRingHom = Ideal.span (Set.range f) := by
    rw [Q.restriction_kernel,blockCompactIdeal]
    apply congrArg Ideal.span
    ext b
    constructor
    · rintro ⟨i,j,hij,rfl⟩
      exact ⟨⟨(i,j),hij⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val.1,u.val.2,u.property,rfl⟩
  have h : H ∈ (coordinateTangentMap Q.restriction).range := by
    refine (mem_tangentRange_iff_annihilates_generators Q.restriction
      Q.restriction_surjective f hker H).mpr ?_
    intro u
    have he := ClassicalFPP.SectionSix.unitaryCompactMatrix_tangent (C := C) H
    exact (congrFun (congrFun he u.val.1) u.val.2).trans
      ((Q.levi_entries _).mp hH _ _ u.property)
  obtain ⟨T,hT⟩ := h
  obtain ⟨j,hj,hi⟩ := Q.ambient_restriction.1
  have ht : j T = H := by
    apply tangentFunctional_injective
    rw [hj,← hT]
    exact (coordinateTangentMap_functional Q.restriction T).symm
  refine ⟨T,?_⟩
  change Q.ambientPair.inclusion T = _
  rw [← hi,LieHom.comp_apply,ht]

theorem block_diagonal (a : Fin (p+q) → ℂ) :
    ∃ T, C.lie (Q.ambientPair.inclusion T) = diagonal a := by
  obtain ⟨H,hH⟩ := compact_diagonal C a
  have hm : P.inclusion H ∈ Q.levi := by
    refine (Q.levi_entries _).mpr fun i j hij ↦ ?_
    rw [hH,diagonal_apply_ne _ (fun h ↦ hij (congrArg d.coordinateBlock h))]
  obtain ⟨T,hT⟩ := (Q.compact_block H).mpr hm
  exact ⟨T,(congrArg C.lie hT).trans hH⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
