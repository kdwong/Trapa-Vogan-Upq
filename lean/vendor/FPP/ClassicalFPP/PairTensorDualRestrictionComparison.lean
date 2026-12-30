import ClassicalFPP.PairTensorDualFactors
import ClassicalFPP.PairFiniteDualRestriction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T U : Representations.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local notation "R" => restrictCompactFunctor r
local notation "T₀" => restrictCompact r T
local notation "U₀" => restrictCompact r U
local notation "TU" => tensorProduct T U hC
local notation "TU₀" => restrictCompact r (TU)
local notation "Tᵛ" => finiteDualModule hC T
local notation "Uᵛ" => finiteDualModule hC U
local notation "TR" => restrictCompact r (Tᵛ)
local notation "UR" => restrictCompact r (Uᵛ)
local notation "c" => Iso.app (restrictCompactTensorIso r hC hB U) T
local notation "cᵛ" => Iso.app (restrictCompactTensorIso r hC hB (Tᵛ)) (Uᵛ)
local notation "d" => restrictCompactFiniteDualIso r hC hB

local instance tensorDualRestrictionFirstFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance tensorDualRestrictionSecondFinite : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)
local instance tensorDualRestrictionProductFinite : FiniteDimensional ℂ (TU).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance tensorDualRestrictionProductRestrictedFinite : FiniteDimensional ℂ (TU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance tensorDualRestrictionRestrictedProductFinite :
    FiniteDimensional ℂ (tensorProduct (T₀) (U₀) hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance tensorDualRestrictionTensorFunctorFinite :
    FiniteDimensional ℂ (((tensorRight U hC) ⋙ (R)).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance tensorDualRestrictionRestrictedFunctorFinite :
    FiniteDimensional ℂ (((R) ⋙ tensorRight (U₀) hB).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

/-- The contragredient comparison between the two restricted tensor sources. -/
def restrictCompactTensorSourceDualIso :
    finiteDualModule hB (tensorProduct (T₀) (U₀) hB) ≅ finiteDualModule hB (TU₀) := by
  let fwd := finiteDualModuleMap hB (c).hom
  let rev := finiteDualModuleMap hB (c).inv
  refine ⟨fwd, rev, ?_, ?_⟩
  · apply hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro v
    exact congrArg (show Module.Dual ℂ (T.V ⊗[ℂ] U.V) from φ) (LinearMap.congr_fun (congrArg (fun f ↦ linearMap f) (c).inv_hom_id) v)
  · apply hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro v
    exact congrArg (show Module.Dual ℂ (T.V ⊗[ℂ] U.V) from φ) (LinearMap.congr_fun (congrArg (fun f ↦ linearMap f) (c).hom_inv_id) v)

local notation "e" => restrictCompactTensorSourceDualIso r hC hB T U
local notation "GT" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "GU" => tensorRight (finiteDualModule hB (U₀)) hB
local notation "GTU" => tensorRight (finiteDualModule hB (TU₀)) hB

/-- The tensor dual comparison on the inducing pair, expressed using the
contragredient of the restriction of the tensor product. -/
def restrictCompactTensorDualCompIso : (GU) ⋙ (GT) ≅ (GTU) :=
  tensorDualCompIso hB (T₀) (U₀) ≪≫ tensorRightFactorIso hB (e)

set_option backward.isDefEq.respectTransparency false in
/-- Reversing the restricted source comparison recovers the ordinary tensor dual comparison. -/
theorem restrictCompactTensorDualCompIso_cancel (X : Representations.{u} Q) :
    (restrictCompactTensorDualCompIso r hC hB T U).hom.app X ≫
      tensorRightFactorMap hB X (finiteDualModuleMap hB (c).inv) =
    (tensorDualCompIso hB (T₀) (U₀)).hom.app X := by
  let f := tensorRightFactorIso hB (e)
  let g := (tensorDualCompIso hB (T₀) (U₀)).hom.app X
  change (g ≫ f.hom.app X) ≫ f.inv.app X = g
  rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5500 in
set_option backward.isDefEq.respectTransparency false in
/-- The contragredient tensor-factor isomorphisms commute with compact restriction. -/
theorem restrictCompactTensorDualFactor_square :
    (cᵛ).inv ≫ (R).map (tensorDualFactorIso hC T U).hom ≫ ((d) (TU)).hom =
      (tensorRight (TR) hB).map ((d) U).hom ≫
        tensorRightFactorMap hB (finiteDualModule hB (U₀)) ((d) T).hom ≫
        (tensorDualFactorIso hB (T₀) (U₀)).hom ≫ finiteDualModuleMap hB (c).hom := by
  apply hom_ext
  apply TensorProduct.ext'
  intro ψ φ
  apply TensorProduct.ext'
  intro t u
  let Z := restrictCompact r (tensorProduct (Uᵛ) (Tᵛ) hC)
  let z : Z.V := ψ ⊗ₜ[ℂ] φ
  have h : linearMap (cᵛ).inv z = z :=
    congrArg (fun f : Z ⟶ Z ↦ linearMap f z) (cᵛ).hom_inv_id
  let f := (tensorDualFactorIso hC T U).hom
  let f₀ := (tensorDualFactorIso hB (T₀) (U₀)).hom
  change (show Module.Dual ℂ (TU).V from linearMap f (linearMap (cᵛ).inv z)) (t ⊗ₜ[ℂ] u) =
    (show Module.Dual ℂ (TU₀).V from
      linearMap (finiteDualModuleMap hB (c).hom) (linearMap f₀ (ψ ⊗ₜ[ℂ] φ))) (t ⊗ₜ[ℂ] u)
  exact (congrArg (fun w : Z.V ↦ (show Module.Dual ℂ (TU).V from linearMap f w) (t ⊗ₜ[ℂ] u)) h).trans
    ((tensorDualFactorIso_tmul hC T U ψ φ t u).trans
      (tensorDualFactorIso_tmul hB (T₀) (U₀) ψ φ t u).symm)

end ClassicalFPP.Representations
