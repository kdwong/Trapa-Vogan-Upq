import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.LieInductionQuotient
noncomputable section

open CategoryTheory ClassicalFPP.Representations TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [R : P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g

local notation "Ind" => pairModule H P Q Z hP hi hinc hder


variable {k : Type u} [LieRing k] [LieAlgebra ℂ k] (K : GKCoordinates B k) [K.Presentation]
  (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
  (i : k →ₗ⁅ℂ⁆ g) (hiK : i.comp K.inclusion = P.inclusion)
  (haK : (i.toLinearMap.rTensor B).comp K.adjoint.coact = P.adjoint.coact.comp i.toLinearMap)

local notation "Uk" => UniversalEnvelopingAlgebra ℂ k
local notation "F" => TauCeti.UniversalEnvelopingAlgebra.map ℂ i
local notation "Y" => CategoryTheory.Functor.obj (restrictLieFunctor i hiK haK) (Ind)

/-- The action of the smaller enveloping algebra on the inducing vectors
commutes with the compact action. -/
def restrictedGeneratorMap (d : TauCeti.Comodule ℂ B Z.V) (hd : Z.coaction = d) :
    letI := EnvelopingCoaction.comodule K.adjoint hK
    letI := d
    letI := tensor ℂ B Uk Z.V
    letI := (Y).coaction
    {f : Hom ℂ B (Uk ⊗[ℂ] Z.V) (Y).V // ∀ a : Uk, ∀ z : Z.V,
      f (a ⊗ₜ[ℂ] z) = F a • compactLieInducedGenerator H Z.action z} := by
  letI := d
  letI := EnvelopingCoaction.comodule K.adjoint hK
  letI := EnvelopingCoaction.comodule P.adjoint hP
  letI := tensor ℂ B Uk Z.V
  letI := tensor ℂ B U Z.V
  letI := (Y).coaction
  let c : Hom ℂ B Uk U :=
    ⟨(F).toLinearMap, EnvelopingCoaction.natural K.adjoint hK P.adjoint hP i haK⟩
  let N := compactLieInductionRelations H Z.action
  let q : Hom ℂ B (U ⊗[ℂ] Z.V) (Y).V :=
    ⟨N.mkQ.restrictScalars ℂ, by
      change _ = (Y).coact.comp _
      rw [restrictLieFunctor_coact]
      exact projection_colinear_of_coaction H P Q Z hP hi hinc hder d hd⟩
  refine ⟨q.comp (Hom.tensorMap c (Hom.id ℂ B Z.V)), fun a z ↦ ?_⟩
  change q (Hom.tensorMap c (Hom.id ℂ B Z.V) (a ⊗ₜ[ℂ] z)) = _
  rw [Hom.tensorMap_tmul]
  change N.mkQ (F a ⊗ₜ[ℂ] z) = F a • N.mkQ (1 ⊗ₜ[ℂ] z)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end ClassicalFPP.RationalInduction
