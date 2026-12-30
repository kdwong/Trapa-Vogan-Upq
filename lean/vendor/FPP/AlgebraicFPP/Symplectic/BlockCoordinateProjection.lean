import ClassicalFPP.UnitaryBlockInduction
import ClassicalFPP.SectionFourRelativeNormalizedInduction

/-! The block projection, its kernel, and the compact restriction. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- The compact projection in the matrix description is a restriction of pairs. -/
def compactRestriction : GKCoordinates.CompactRestriction P Q.ambientPair where
  coordinate := Q.restriction
  tangent := Q.ambient_restriction.1.choose
  inclusion_eq := Q.ambient_restriction.1.choose_spec.2.symm
  tangent_eq t := (Q.ambient_restriction.1.choose_spec.1 t).symm
  adjoint_eq := by
    letI := P.adjoint
    have e : Q.ambientPair.adjoint = TauCeti.Comodule.Corestrict Q.restriction.toCoalgHom :=
      Q.ambient_restriction.2
    rw [e]
    rfl

theorem projection_levi (x : Q.levi) :
    Q.projection (LieSubalgebra.inclusion Q.levi_le x) = x := by
  apply Subtype.ext
  apply (show Function.Injective C.lie from C.lie.injective)
  refine Matrix.ext fun i k ↦ ?_
  rw [Q.projection_entries]
  split
  · rfl
  · exact ((Q.levi_entries _).mp x.property i k ‹_›).symm

theorem radical_iff (x : g) :
    x ∈ Q.radical ↔ ∃ y : Q.parabolic, Q.projection y = 0 ∧ y.val = x := by
  constructor
  · intro h
    have hx : x ∈ Q.parabolic := (Q.parabolic_entries x).mpr fun i k hik ↦
      (Q.radical_entries x).mp h i k (not_lt_of_ge hik.le)
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    apply Subtype.ext
    apply (show Function.Injective C.lie from C.lie.injective)
    change C.lie _ = C.lie 0
    rw [map_zero]
    refine Matrix.ext fun i k ↦ ?_
    rw [Q.projection_entries]
    split
    next he => exact (Q.radical_entries x).mp h i k (not_lt_of_ge he.le)
    next => rfl
  rintro ⟨y,hy,rfl⟩
  refine (Q.radical_entries _).mpr fun i k hik ↦ ?_
  rcases (not_lt.mp hik).eq_or_lt with he|hl
  · have hz := Q.projection_entries y i k
    rw [hy,if_pos he] at hz
    exact hz.symm.trans (by change C.lie 0 i k = 0; rw [map_zero]; rfl)
  · exact (Q.parabolic_entries _).mp y.property i k hl

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
