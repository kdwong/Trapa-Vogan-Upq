import SharedGK.CharacterTwists.CharacterRestriction
import ClassicalFPP.UnitaryBlockInduction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing h] [LieAlgebra ℂ h]

/-- Restriction of an actual character along a compatible Lie inclusion,
with the compact coordinate algebra unchanged. -/
def restrictPairCharacterLie {P : GKCoordinates A g} {Q : GKCoordinates A h}
    (χ : PairCharacter P) (j : h →ₗ⁅ℂ⁆ g)
    (hj : UnitaryMatrixCoordinates.PairLieInclusion Q P j) : PairCharacter Q where
  value := χ.value
  differential := χ.differential.comp j
  adjoint := by
    intro x
    change (χ.differential.toLinearMap.comp j.toLinearMap).rTensor A (Q.adjoint.coact x) =
      χ.differential (j x) ⊗ₜ[ℂ] (1 : A)
    rw [LinearMap.rTensor_comp_apply]
    have he := LinearMap.congr_fun hj.2 x
    change j.toLinearMap.rTensor A (Q.adjoint.coact x) = P.adjoint.coact (j x) at he
    rw [he]
    exact χ.adjoint (j x)
  tangent := by
    intro D
    have he := congrArg (fun f : AlgebraicGroupLieAlgebra ℂ A →ₗ⁅ℂ⁆ g ↦ f D) hj.1
    change j (Q.inclusion D) = P.inclusion D at he
    change χ.differential (j (Q.inclusion D)) = tangentFunctional A D (χ.value : A)
    rw [he, χ.tangent]

theorem restrictPairCharacterLie_compatible {P : GKCoordinates A g} {Q : GKCoordinates A h}
    (χ : PairCharacter P) (j : h →ₗ⁅ℂ⁆ g)
    (hj : UnitaryMatrixCoordinates.PairLieInclusion Q P j) :
    PairCharactersCompatible χ (restrictPairCharacterLie χ j hj) j (AlgHom.id ℂ A) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- Restriction of an actual character along the compact algebraic group
map, using its original tangent comparison and adjoint coaction. -/
def restrictPairCharacterCompact {P : GKCoordinates A g} {Q : GKCoordinates B g}
    (χ : PairCharacter P) (r : A →ₐc[ℂ] B)
    (hr : UnitaryMatrixCoordinates.PairCompactRestriction P Q r) : PairCharacter Q where
  value := ⟨r (χ.value : A), IsGroupLikeElem.map r χ.value.isGroupLikeElem_val⟩
  differential := χ.differential
  adjoint := by
    intro x
    letI := P.adjoint
    have he : Q.adjoint.coact x = TensorProduct.map LinearMap.id r.toAlgHom.toLinearMap
        (P.adjoint.coact x) := by
      rw [hr.2, TauCeti.Comodule.corestrict_coact_apply]
      rfl
    have hn (z : g ⊗[ℂ] A) :
        χ.differential.toLinearMap.rTensor B (TensorProduct.map LinearMap.id r.toAlgHom.toLinearMap z) =
          TensorProduct.map LinearMap.id r.toAlgHom.toLinearMap
            (χ.differential.toLinearMap.rTensor A z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul y a => rfl
    change χ.differential.toLinearMap.rTensor B (Q.adjoint.coact x) =
      χ.differential x ⊗ₜ[ℂ] (1 : B)
    rw [he, hn, χ.adjoint, TensorProduct.map_tmul, LinearMap.id_apply]
    change χ.differential x ⊗ₜ[ℂ] r (1 : A) = χ.differential x ⊗ₜ[ℂ] (1 : B)
    rw [map_one r]
  tangent := by
    intro D
    obtain ⟨j, hf, hi⟩ := hr.1
    have he := congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ g ↦ f D) hi
    change P.inclusion (j D) = Q.inclusion D at he
    change χ.differential (Q.inclusion D) = tangentFunctional B D (r (χ.value : A))
    rw [← he, χ.tangent]
    exact LinearMap.congr_fun (hf D) (χ.value : A)

theorem restrictPairCharacterCompact_compatible {P : GKCoordinates A g} {Q : GKCoordinates B g}
    (χ : PairCharacter P) (r : A →ₐc[ℂ] B)
    (hr : UnitaryMatrixCoordinates.PairCompactRestriction P Q r) :
    PairCharactersCompatible χ (restrictPairCharacterCompact χ r hr) LieHom.id r.toAlgHom :=
  ⟨rfl, fun _ ↦ rfl⟩

end ClassicalFPP.SectionFour
