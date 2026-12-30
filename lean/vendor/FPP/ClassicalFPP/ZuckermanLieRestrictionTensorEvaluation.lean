import SharedGK.Modules.Basic
import ClassicalFPP.ZuckermanLieRestrictionTensor
import ClassicalFPP.LieRestrictionTensorEvaluation

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

universe u

open TauCeti.Comodule

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "T₀" => restrictCompact r T
local notation "Tₖ" => Functor.obj (L) T
local notation "T₀ₖ" => restrictCompact s (Tₖ)
local notation "Tₖ₀" => Functor.obj (L₀) (T₀)

local instance evaluationTensorRestrictionFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance evaluationTensorLieFinite : FiniteDimensional ℂ (Tₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance evaluationTensorLieRestrictionFinite : FiniteDimensional ℂ (T₀ₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance evaluationTensorRestrictionLieFinite : FiniteDimensional ℂ (Tₖ₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- Compact restriction and Lie restriction commute with evaluation
of the dual tensor factor. -/
theorem zuckermanLieRestrictionCoefficient_eval (X : Representations.{u} Q)
    (w : (tensorProduct X (finiteDualModule hB (T₀)) hB).V) (x : T.V) :
    tensorDualEval hB (T₀ₖ) ((L₀).obj X)
      (linearMap ((zuckermanLieRestrictionCoefficientIso H r s hrs hB hp hq ip iq T).hom.app X) w) x =
        tensorDualEval hB (T₀) X w x := by
  let k := zuckermanLieRestrictionCoefficientIso H r s hrs hB hp hq ip iq T
  let F : (tensorProduct X (finiteDualModule hB (T₀)) hB).V →ₗ[ℂ]
      (tensorProduct X (finiteDualModule hB (T₀)) hB).V := linearMap (P := Q₀) (k.hom.app X)
  have h : F = LinearMap.id := by
    apply TensorProduct.ext'
    intro v φ
    rfl
  exact congrArg (fun z ↦ tensorDualEval hB (T₀) X z x) (LinearMap.congr_fun h w)

end ClassicalFPP.RationalInduction
