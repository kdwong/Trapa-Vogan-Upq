import AlgebraicFPP.InductionStageRelative

/-! The exterior tensor description of cochains at a reductive induction stage. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalInduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ g] (Q : InductionStage P B)

local notation "hC" => R.separates
local notation "hB" => Q.ambientPresentation.separates
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "r" => Q.compact
local notation "M" => Q.restrictedCompactPair
local notation "s" => Q.compactLieRestriction
local notation "hK" => (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket
local notation "hM" => Q.restrictedCompactPresentation.preservesBracket
local notation "hp" => P.tangentImagePair_adjoint hC R.conjugate_inclusion
local notation "hq" => P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact
local notation "ip" => P.tangentImagePair_inclusion hC R.conjugate_inclusion
local notation "iq" => P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact
local notation "dp" => R.adjoint_differential
local notation "dq" => Q.ambientPresentation.adjoint_differential
local notation "ResK" => P.compactRestrictionFunctor
local notation "ResM" => Q.restrictAmbientToCompact
local notation "H" => (M).tangentImage
local notation "L" => (M).tangentImagePair hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hi" => (M).tangentImagePair_adjoint hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hinc" => (M).tangentImagePair_inclusion hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hder" => Q.restrictedCompactPresentation.adjoint_differential
local notation "hL" => (M).inclusion.surjective_rangeRestrict
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL)
local notation:max "CoH" n:arg => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj
local notation:max "Wᶜ" n:arg => LieCochain.relativeExteriorGKModule H M L hM hi hB hinc hder n
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "Bᶜ" T:arg => corestrictRationalComodule Q.compact.coordinate.toCoalgHom (T).coaction
local notation:max "T₀" T:arg => restrictCompact s T
local notation:max "eᶜ" X:arg T:arg => LieCochain.relativePairCochainHomEquiv
  H M L hM hi hB hinc hder ((Gᵀ T).obj ((ResM).obj X))

/-- The tensor description of relative cochains, retaining the original
compact coaction on the inducing module. -/
def compactCochainEquiv
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (X : Representations.{0} Q.ambientPair) (n : ℕ) :
    letI := Q.exteriorCompact n
    letI := Bᶜ T
    letI := tensor ℂ B (Eᶜ n) T.V
    letI := X.coaction
    (Q.compactCoefficientComplex T X).X n ≃ₗ[ℂ] Hom ℂ B ((Eᶜ n) ⊗[ℂ] T.V) X.V := by
  let W := Wᶜ n
  let Y := (ResM).obj X
  let B₀ := (restrictLieFunctor (H).incl hinc hi).obj (T₀ T)
  let S := tensorProduct W B₀ hB
  letI := Q.exteriorCompact n
  letI := Bᶜ T
  letI := tensor ℂ B (Eᶜ n) T.V
  letI := X.coaction
  have hcY : Y.coaction = X.coaction := inflate_coaction P.tangentImage.incl iq hq X
  have hcB : B₀.coaction = Bᶜ T :=
    (inflate_coaction (H).incl hinc hi (T₀ T)).trans (restrictCompact_coaction s T)
  have hcW : W.coaction = Q.exteriorCompact n :=
    LieCochain.relativeExterior_coaction H M L hM hi hB hinc hder n
  have hcS : S.coaction = tensor ℂ B (Eᶜ n) T.V := by
    refine (tensorProduct_coaction W B₀ hB).trans ?_
    rw [hcW,hcB] <;> rfl
  let j := LieCochain.relativePairCochainTensorHomEquiv H L hM hi hB hinc hder hL (T₀ T) Y n
  exact j.symm.trans (homAlongCoaction (U := (Eᶜ n) ⊗[ℂ] T.V) (V := X.V) hcS hcY)

set_option allowUnsafeReducibility true in
attribute [local reducible] restrictLieFunctor inflate Langlands.HarishChandra.ofActions

/-- Evaluating a cochain on a simple tensor is the duality pairing
on its compact coefficient. -/
theorem compactCochainEquiv_apply
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (z : (Q.compactCoefficientComplex T X).X n) (w : Eᶜ n) (v : T.V) :
    letI := Q.exteriorCompact n
    letI := Bᶜ T
    letI := tensor ℂ B (Eᶜ n) T.V
    letI := X.coaction
    Q.compactCochainEquiv T X n z (w ⊗ₜ[ℂ] v) =
      tensorDualEval hB (T₀ T) ((ResM).obj X) (((eᶜ X T n).symm z) w) v := rfl

end InductionStage

end ClassicalFPP
