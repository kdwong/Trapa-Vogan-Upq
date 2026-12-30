import ClassicalFPP.EnvelopingActionCoaction
import ClassicalFPP.ParabolicCompactPBW

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (Z : Representations.{v} Q.leviPair)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The coefficient of the comparison on an enveloping element and an
inducing vector is the Levi action of its relative PBW projection. -/
def envelopingCoefficient : U 𝔤 ⊗[ℂ] Z.V →ₗ[ℂ] Z.V :=
  (TensorProduct.lift (UniversalEnvelopingAlgebra.lift ℂ Z.action).toLinearMap).comp
    (TensorProduct.map Q.envelopingProjection LinearMap.id)

@[simp] theorem envelopingCoefficient_tmul (u : U 𝔤) (z : Z.V) :
    Q.envelopingCoefficient Z (u ⊗ₜ[ℂ] z) =
      UniversalEnvelopingAlgebra.lift ℂ Z.action (Q.envelopingProjection u) z := rfl

/-- The coefficient map for the comparison is equivariant for the
rational compact Levi action. -/
theorem envelopingCoefficient_rational :
    letI := Q.ambientEnvelopingCoaction
    letI := Z.coaction
    letI := TauCeti.Comodule.tensor ℂ B (U 𝔤) Z.V
    (Q.envelopingCoefficient Z).rTensor B ∘ₗ
      (TauCeti.Comodule.coact (R := ℂ) (C := B) (M := U 𝔤 ⊗[ℂ] Z.V)) =
        Z.coact.comp (Q.envelopingCoefficient Z) := by
  let _ := Z.coaction
  let _ := Q.leviPair.adjoint
  let _ := Q.ambientEnvelopingCoaction
  let _ := Q.leviEnvelopingCoaction
  let _ := TauCeti.Comodule.tensor ℂ B (U 𝔤) Z.V
  let _ := TauCeti.Comodule.tensor ℂ B (U Q.l) Z.V
  let _ := TauCeti.Comodule.tensor ℂ B Q.l Z.V
  have h (x : Q.l) (z : Z.V) :
      Z.coact (Z.action x z) = (TensorProduct.lift Z.action.toLinearMap).rTensor B
        (TauCeti.Comodule.tensorCombine (Q.leviPair.adjoint.coact x ⊗ₜ[ℂ] Z.coact z)) := by
    obtain ⟨f, hf⟩ := Z.covariance
    have e := (f.map_coact_apply (x ⊗ₜ[ℂ] z)).symm
    change Z.coact (f.toLinearMap (x ⊗ₜ[ℂ] z)) =
      f.toLinearMap.rTensor B
        ((TauCeti.Comodule.tensor ℂ B Q.l Z.V).coact (x ⊗ₜ[ℂ] z)) at e
    rw [hf, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul] at e
    exact e
  let F : TauCeti.Comodule.Hom ℂ B (U 𝔤) (U Q.l) :=
    ⟨Q.envelopingProjection, Q.envelopingProjection_rational⟩
  let E : TauCeti.Comodule.Hom ℂ B (U Q.l ⊗[ℂ] Z.V) Z.V :=
    ⟨TensorProduct.lift (UniversalEnvelopingAlgebra.lift ℂ Z.action).toLinearMap,
      EnvelopingCoaction.action_rational Q.leviPair.adjoint Q.levi_preservesBracket
        Z.coaction Z.action h⟩
  let G := TauCeti.Comodule.Hom.tensorMap F (TauCeti.Comodule.Hom.id ℂ B Z.V)
  exact (E.comp G).map_coact

end ClassicalFPP.ProperThetaStableParabolic
