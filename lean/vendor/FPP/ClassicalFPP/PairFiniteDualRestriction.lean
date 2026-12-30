import ClassicalFPP.PairTensorCoinvariantAdjunction

noncomputable section
open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations
universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local instance finiteDualRestrictionFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- Compact restriction commutes with the contragredient of a finite-dimensional module. -/
def restrictCompactFiniteDualIso :
    restrictCompact r (finiteDualModule hC T) ≅ finiteDualModule hB (restrictCompact r T) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ (Module.Dual ℂ T.V)) ⟨fun _ _ ↦ rfl, ?_⟩
  symm
  apply colinear_of_algebraicPoints hB
  intro p φ
  let ψ : Module.Dual ℂ T.V := φ
  apply LinearMap.ext
  intro t
  let p' : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  let q := restrictCompactPoints r p'
  have ht := restrictCompact_atPoint r T (p'⁻¹).ofConv t
  change atPoint (p'⁻¹).ofConv (restrictCompact r T).coaction t =
    atPoint ((restrictCompactPoints r) (p'⁻¹)).ofConv T.coaction t at ht
  rw [map_inv] at ht
  exact (congrArg (fun ψ : Module.Dual ℂ T.V ↦ ψ t)
    (restrictCompact_atPoint r (finiteDualModule hC T) p φ)).trans
    ((finiteDualModule_atPoint hC T q φ t).trans
      ((congrArg (fun v : T.V ↦ ψ v) ht).symm.trans
        (finiteDualModule_atPoint hB (restrictCompact r T) p' φ t).symm))

local notation "Res" => restrictCompactFunctor r
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (restrictCompact r T)) hB

/-- The ordinary tensor identity with a finite contragredient, on the same dual space. -/
def restrictCompactTensorDualIso : (G) ⋙ (Res) ≅ (Res) ⋙ (G₀) :=
  restrictCompactTensorIso r hC hB (finiteDualModule hC T) ≪≫
    Functor.isoWhiskerLeft (Res) (tensorRightFactorIso hB
      (restrictCompactFiniteDualIso r hC hB T))

local instance restrictedDualRestrictionFinite :
    FiniteDimensional ℂ (restrictCompact r (finiteDualModule hC T)).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))

/-- Restriction of the bidual evaluation agrees with the contragredient restriction isomorphism. -/
theorem restrictCompactFiniteDualIso_bidual :
    (Res).map (finiteDualModuleBidualIso hC T).hom ≫
        (restrictCompactFiniteDualIso r hC hB (finiteDualModule hC T)).hom =
      (finiteDualModuleBidualIso hB (restrictCompact r T)).hom ≫
        finiteDualModuleMap hB (restrictCompactFiniteDualIso r hC hB T).hom := by
  apply hom_ext
  apply LinearMap.ext
  intro t
  apply LinearMap.ext
  intro φ
  rfl

end ClassicalFPP.Representations
