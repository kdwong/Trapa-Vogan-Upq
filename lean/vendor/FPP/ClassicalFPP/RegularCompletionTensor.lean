import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.CompactRegularHom
import ClassicalFPP.CompactRegularDensity
import ClassicalFPP.RegularHomTensor
import ClassicalFPP.PairTensorAdjunction

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)

local notation "ℋ" => algebra D hD hfin P hP
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "hr" => CompactHecke.compactRegularCoaction D hD hfin
local notation "E" => CompactHecke.regularDensityEquiv D hD hfin i₀ h₀

/-- The full regular-module completion before taking the locally unital part. -/
abbrev RegularCompletion (X : Representations.{u} P) :=
  BalancedTensor.intertwiners (X := ℋ) (Y := X.V)
    (NonUnitalAlgHom.lmul ℂ ℋ) (action D hD hfin hP X)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Express the regular-module completion using the coordinate comodule. -/
def regularCompletionCoordinateHomEquiv (X : Representations.{u} P) :
    letI := cr
    letI := X.coaction
    RegularCompletion D hD hfin hP X ≃ₗ[ℂ] Hom ℂ C C X.V :=
  (regularPairCompactComoduleHomEquiv D hD hfin hP X hC).trans
    (@homPrecompEquiv C C (CompactHecke.algebra D : Type _) X.V
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      (cr) (hr) X.coaction hC (E)
      (CompactHecke.regularDensityEquiv_colinear D hD hfin i₀ h₀ hC))

variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)

local notation "Y" => CategoryTheory.Functor.obj
  (Representations.tensorRight (Representations.finiteDualModule hC T) hC) X

theorem regularTensor_coaction :
    Representations.coaction (Y) = tensorCoaction (finiteDual T.coaction hC) X.coaction := by
  refine (Representations.tensorProduct_coaction X (Representations.finiteDualModule hC T) hC).trans ?_
  unfold Representations.finiteDualModule
  rw [Representations.coaction_ofCoefficients]
  rfl

def regularTensorCoordinateEquiv :
    RegularCompletion D hD hfin hP (Y) ≃ₗ[ℂ]
      linearIntertwiners (cr) (tensorCoaction (finiteDual T.coaction hC) X.coaction) :=
  (regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC (Y)).trans
    (homAlongCoaction rfl (regularTensor_coaction hC T X))

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full regular-module completion commutes, as a vector space, with
tensoring by the contragredient of a finite-dimensional ambient module. -/
def regularCompletionTensorDualEquiv
    (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P) :
    RegularCompletion D hD hfin hP
      ((Representations.tensorRight (Representations.finiteDualModule hC T) hC).obj X) ≃ₗ[ℂ]
        (RegularCompletion D hD hfin hP X) ⊗[ℂ] Module.Dual ℂ T.V := by
  let a := regularTensorCoordinateEquiv D hD hfin i₀ h₀ hP hC T X
  let b := regularHomTensorDualEquiv T.coaction X.coaction hC
  let d := regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
  exact a.trans (b.trans (TensorProduct.congr d.symm (LinearEquiv.refl ℂ _)))

end ClassicalFPP.PairHecke
