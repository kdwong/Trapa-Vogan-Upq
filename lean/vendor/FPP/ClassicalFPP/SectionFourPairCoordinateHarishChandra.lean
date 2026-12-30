import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourCorestrictFiniteMultiplicities
import ClassicalFPP.SectionFourEnvelopingFiniteTransport

/-! Harish--Chandra modules under simultaneous coordinate and Lie equivalences. -/

noncomputable section
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour
universe u
variable {A B g h : Type u}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

/-- Simultaneous coordinate and Lie equivalences preserve finite
generation and all rational compact multiplicities of the same module. -/
theorem pairCoordinateTransport_harishChandra
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation] (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
    (φ : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)) (j : h ≃ₗ⁅ℂ⁆ g)
    (hinc : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (x : h),
      j (atPoint k Q.adjoint x) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j x))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (Y : Representations.{u} P) (hY : Y.IsHarishChandra) :
    (pairCoordinateTransport P Q φ.toBialgHom j.toLieHom hinc hadj hB Y).IsHarishChandra := by
  rw [Representations.isHarishChandra_iff] at hY ⊢
  constructor
  · exact finite_enveloping_comp_lieEquiv j Y.action hY.1
  · rw [pairCoordinateTransport_coaction]
    exact corestrict_finiteMultiplicities_of_bialgEquiv φ Y.coaction hY.2

/-- Inverse transport across the same coordinate isomorphism preserves
the Harish-Chandra property and irreducibility. -/
theorem pairCoordinateEquivalenceOfIso_inverse_admissibility
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation] (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (φ : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B)) (j : h ≃ₗ⁅ℂ⁆ g)
    (hinc : ∀ D, j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ.toBialgHom D))
    (hadj : ∀ (k : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (x : h),
      j (atPoint k Q.adjoint x) = atPoint (k.comp φ.toBialgHom.toAlgHom) P.adjoint (j x))
    (Y : Representations.{u} Q) (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    let W := (pairCoordinateEquivalenceOfIso P Q hB φ j hinc hadj).inverse.obj Y
    W.IsHarishChandra ∧ W.IsIrreducible := by
  dsimp only [pairCoordinateEquivalenceOfIso, pairCoordinateTransportEquivalence,
    pairCoordinateTransportFunctor]
  constructor
  · rw [Representations.isHarishChandra_iff] at hY ⊢
    refine ⟨finite_enveloping_comp_lieEquiv j.symm Y.action hY.1, ?_⟩
    rw [pairCoordinateTransport_coaction]
    exact corestrict_finiteMultiplicities_of_bialgEquiv φ.symm Y.coaction hY.2
  · apply pairCoordinateTransport_irreducible
    · exact hI
    · exact φ.symm.injective
    · exact j.symm.surjective

end ClassicalFPP.SectionFour
