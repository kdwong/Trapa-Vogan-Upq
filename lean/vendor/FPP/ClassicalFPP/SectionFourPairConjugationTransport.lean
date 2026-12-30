import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourProductRealConjugation
import ClassicalFPP.CompactLieHermitianConjugation

noncomputable section
open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.SectionFour

universe u

theorem algebraicPointsSeparate_algEquiv
    {S R : Type*} [CommRing S] [Algebra ℂ S] [CommRing R] [Algebra ℂ R]
    (φ : S ≃ₐ[ℂ] R) (hS : AlgebraicPointsSeparate S) : AlgebraicPointsSeparate R := by
  intro x y he
  apply φ.symm.injective
  apply hS
  intro f
  exact he (f.comp φ.symm.toAlgHom)

variable {B C g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates C h) [Q.Presentation]
  (φ : B →ₐc[ℂ] C) (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)
  (Γ : PairConjugation P) (γ : CoordinateConjugation C)
  (κ : h ≃ₛₗ[starRingEnd ℂ] h)
  (hκ : ∀ z, j (κ z) = Γ.lie (j z))
  (hφ : ∀ x, φ (Γ.coordinate.equiv x) = γ.equiv (φ x))
  (hinc : ∀ D : AlgebraicGroupLieAlgebra ℂ C,
    j (Q.inclusion D) = P.inclusion (coordinateTangentMap φ D))
  (hadj : ∀ (k : C →ₐ[ℂ] ℂ) (z : h),
    j (atPoint k Q.adjoint z) = atPoint (k.comp φ.toAlgHom) P.adjoint (j z))

/-- Compatible coordinate and Lie identifications transport the real
conjugation of an algebraic pair. -/
def pairCoordinateConjugation : PairConjugation Q where
  coordinate := γ
  lie := κ
  involutive z := hj <| (hκ (κ z)).trans
    ((congrArg Γ.lie (hκ z)).trans (Γ.involutive (j z)))
  bracket z w := hj (by rw [hκ, LieHom.map_lie, Γ.bracket, LieHom.map_lie, hκ, hκ])
  adjoint k z := hj <| calc
    j (κ (atPoint k.ofConv Q.adjoint z)) = Γ.lie (j (atPoint k.ofConv Q.adjoint z)) := hκ _
    _ = Γ.lie (atPoint (k.ofConv.comp φ.toAlgHom) P.adjoint (j z)) := congrArg Γ.lie (hadj _ _)
    _ = atPoint (Γ.coordinate.point (toConv (k.ofConv.comp φ.toAlgHom))).ofConv
        P.adjoint (Γ.lie (j z)) := Γ.adjoint _ _
    _ = atPoint ((γ.point k).ofConv.comp φ.toAlgHom) P.adjoint (j (κ z)) := by
      rw [coordinatePoint_pull_conjugation φ Γ.coordinate γ hφ, ← hκ]
    _ = j (atPoint (γ.point k).ofConv Q.adjoint (κ z)) := (hadj _ _).symm
  inclusion D := hj <| calc
    j (κ (Q.inclusion D)) = Γ.lie (j (Q.inclusion D)) := hκ _
    _ = Γ.lie (P.inclusion (coordinateTangentMap φ D)) := congrArg Γ.lie (hinc _)
    _ = P.inclusion (Γ.coordinate.tangent (coordinateTangentMap φ D)) := Γ.inclusion _
    _ = P.inclusion (coordinateTangentMap φ (γ.tangent D)) :=
      congrArg P.inclusion (coordinateTangentMap_conjugation_of_intertwines φ Γ.coordinate γ hφ D).symm
    _ = j (Q.inclusion (γ.tangent D)) := (hinc _).symm

/-- The transported representation retains every value of the original
invariant Hermitian form. -/
theorem exists_pairCoordinateTransport_form
    (hC : AlgebraicPointsSeparate C) (X : Representations.{u} P)
    (H : X.InvariantHermitianForm Γ) :
    ∃ K : (pairCoordinateTransport P Q φ j hinc hadj hC X).InvariantHermitianForm
        (pairCoordinateConjugation P Q φ j hj Γ γ κ hκ hφ hinc hadj),
      K.toForm = H.toForm := by
  refine ⟨{ toForm := H.toForm
            hermitian := H.hermitian
            lieInvariant := ?_
            compactInvariant := ?_ }, rfl⟩
  · intro z v w
    change X.V at v w
    change H.toForm (X.action (j z) v) w = H.toForm v (-X.action (j (κ z)) w)
    rw [hκ]
    exact H.lieInvariant _ _ _
  · intro k v w
    change X.V at v w
    rw [pairCoordinateTransport_coaction]
    have ev := pairCoordinate_corestrict_atPoint φ X.coaction (γ.point k).ofConv v
    have ew := pairCoordinate_corestrict_atPoint φ X.coaction k.ofConv w
    have he := H.compactInvariant (toConv (k.ofConv.comp φ.toAlgHom)) v w
    rw [coordinatePoint_pull_conjugation φ Γ.coordinate γ hφ] at he
    exact (congrArg₂ (fun x y : X.V ↦ H.toForm x y) ev ew).trans he

end ClassicalFPP.SectionFour
