import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.PairTensor

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

set_option maxHeartbeats 900000

set_option allowUnsafeReducibility true in
attribute [local reducible] Langlands.HarishChandra.ofActions

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hB : AlgebraicPointsSeparate B) (Z : Representations.{u} Q) (X : Representations.{u} P)

private abbrev restrictedX : Representations.{u} Q := (restrictLieFunctor H.incl hinc hi).obj X

local notation "Xᵣ" => restrictedX H P Q hi hinc X
local notation "Zₓ" => tensorProduct Z Xᵣ hB
local notation "I" => pairModule H P Q Z hP hi hinc hder
local notation "Iₓ" => pairModule H P Q Zₓ hP hi hinc hder
local notation "Y" => tensorProduct I X hB
local notation "J" => compactLieInducedGenerator H Z.action

private abbrev tensorGenerator : (Zₓ).V →ₗ[ℂ] (Y).V := (J).rTensor X.V

private theorem tensorGenerator_intertwines (x : H) (v : (Zₓ).V) :
    tensorGenerator H P Q hP hi hinc hder hB Z X ((Zₓ).action x v) =
      (Y).action (x : g) (tensorGenerator H P Q hP hi hinc hder hB Z X v) := by
  let f := tensorGenerator H P Q hP hi hinc hder hB Z X
  have hf : f.comp ((Zₓ).action x) = ((Y).action (x : g)).comp f := by
    apply TensorProduct.ext'
    intro z w
    have hJ : J (Z.action x z) = (I).action (x : g) (J z) :=
      (compactLieInducedGenerator_intertwines H Z.action x z).symm
    have hX : (Xᵣ).action x w = X.action (x : g) w := rfl
    change f ((Zₓ).action x (z ⊗ₜ[ℂ] w)) = (Y).action (x : g) (J z ⊗ₜ[ℂ] w)
    rw [tensorProduct_action_tmul Z Xᵣ hB, map_add]
    change J (Z.action x z) ⊗ₜ[ℂ] w + J z ⊗ₜ[ℂ] (Xᵣ).action x w =
      (Y).action (x : g) (J z ⊗ₜ[ℂ] w)
    rw [hJ, hX]
    exact (tensorProduct_action_tmul I X hB (x : g) (J z) w).symm
  exact DFunLike.congr_fun hf v

private theorem tensorGenerator_colinear :
    ((tensorGenerator H P Q hP hi hinc hder hB Z X).rTensor B).comp (Zₓ).coact =
      (Y).coact.comp (tensorGenerator H P Q hP hi hinc hder hB Z X) := by
  let _ := Z.coaction
  let _ := (I).coaction
  let _ := X.coaction
  let _ := tensor ℂ B Z.V X.V
  let _ := tensor ℂ B (I).V X.V
  let j : Hom ℂ B Z.V (I).V := by
    refine ⟨J, ?_⟩
    change (J).rTensor B ∘ₗ Z.coact = (I).coact.comp J
    unfold Representations.coact
    rw [pairModule_coaction]
    exact generator_rational H Z.action P.adjoint hP Q.adjoint Z.coaction hi
      (inducing_covariance H Q Z)
  have e : (Xᵣ).coaction = X.coaction := inflate_coaction H.incl hinc hi X
  unfold Representations.coact
  rw [tensorProduct_coaction, tensorProduct_coaction, e]
  exact (Hom.tensorMap j (Hom.id ℂ B X.V)).map_coact

private theorem exists_pairInducedTensorHom :
    ∃ F : Iₓ ⟶ Y, ∀ v, linearMap F (compactLieInducedGenerator H (Zₓ).action v) =
      tensorGenerator H P Q hP hi hinc hder hB Z X v :=
  exists_pairInducedLift H P Q Zₓ hP hi hinc hder Y
    (tensorGenerator H P Q hP hi hinc hder hB Z X)
    (tensorGenerator_intertwines H P Q hP hi hinc hder hB Z X)
    (tensorGenerator_colinear H P Q hP hi hinc hder hB Z X)

/-- The natural map from induction of the tensor coefficient to the tensor
of induction with the ambient module. -/
def pairInducedTensorHom : Iₓ ⟶ Y :=
  (exists_pairInducedTensorHom H P Q hP hi hinc hder hB Z X).choose

@[simp] theorem pairInducedTensorHom_generator (z : Z.V) (v : X.V) :
    linearMap (pairInducedTensorHom H P Q hP hi hinc hder hB Z X)
      (compactLieInducedGenerator H (Zₓ).action (z ⊗ₜ[ℂ] v)) = J z ⊗ₜ[ℂ] v :=
  (exists_pairInducedTensorHom H P Q hP hi hinc hder hB Z X).choose_spec (z ⊗ₜ[ℂ] v)

end ClassicalFPP.RationalInduction
