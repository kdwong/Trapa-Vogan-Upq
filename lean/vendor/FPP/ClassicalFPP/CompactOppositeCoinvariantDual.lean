import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.CompactOppositeTopHomology
import ClassicalFPP.PairFiniteDualCoinvariants
import ClassicalFPP.RationalActionInvariantEquiv
import ClassicalFPP.LieRestrictionTensor

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "O" => Q.compactOppositeParabolicPair hC hB
local notation "N" => Q.compactOppositeNilradical
local notation "iN" => LieSubalgebra.incl (Q.compactOppositeNilradical)
private abbrev nilradicalCoaction : TauCeti.Comodule ℂ B (N) := Q.compactOppositeRadicalCoaction hC hB
local notation "cN" => Q.nilradicalCoaction hC hB

set_option backward.isDefEq.respectTransparency false in
/-- The actual compact opposite nilradical inclusion is rationally equivariant. -/
theorem compactOppositeNilradicalIncl_colinear :
    (iN).toLinearMap.rTensor B ∘ₗ (cN).coact = (O).adjoint.coact ∘ₗ (iN).toLinearMap := by
  letI := (O).adjoint
  exact (TauCeti.Subcomodule.subtype (Q.compactOppositeRadicalSubcomodule hC hB)).map_coact

private theorem coefficient_atPoint (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))
    (p : B →ₐ[ℂ] ℂ) (x : N) (v : Y.V) :
    atPoint p Y.coaction (Y.action ((iN) x) v) =
      Y.action ((iN) (atPoint p (cN) x)) (atPoint p Y.coaction v) := by
  have hi : atPoint p (O).adjoint ((iN) x) = (iN) (atPoint p (cN) x) :=
    atPoint_natural p (iN).toLinearMap (Q.compactOppositeNilradicalIncl_colinear hC hB) x
  rw [← hi]
  exact Y.atPoint_action p ((iN) x) v

variable (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))

/-- The Lie coinvariants of the actual compact opposite nilradical. -/
abbrev CompactOppositeNilradicalCoinvariants : Type u :=
  ActionCoinvariants (Y.action.toLinearMap.comp (iN).toLinearMap)

/-- The actual rational compact Levi coaction on nilradical coinvariants. -/
abbrev compactOppositeNilradicalCoinvariantCoaction :
    TauCeti.Comodule ℂ B (Q.CompactOppositeNilradicalCoinvariants hC hB Y) :=
  Representations.subalgebraCoinvariantComodule hB Y (N) (cN)
    (Q.compactOppositeNilradicalIncl_colinear hC hB)

section FiniteDual

variable [FiniteDimensional ℂ Y.V]
local notation "Ydual" => Representations.finiteDualModule hB Y

/-- The ordinary dual of actual nilradical coinvariants is the actual contragredient invariant space. -/
def compactOppositeFiniteDualInvariantsEquiv :
    Module.Dual ℂ (Q.CompactOppositeNilradicalCoinvariants hC hB Y) ≃ₗ[ℂ]
      Q.compactOppositeNilradicalInvariants hC hB (Ydual) :=
  Representations.finiteDualSubalgebraInvariantsEquiv hB Y (N)

set_option backward.isDefEq.respectTransparency false in
/-- The actual nilradical duality respects the rational compact Levi action. -/
def compactOppositeFiniteDualInvariantsHom :
    letI := finiteDual (Q.compactOppositeNilradicalCoinvariantCoaction hC hB Y) hB
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Ydual)
    Hom ℂ B (Module.Dual ℂ (Q.CompactOppositeNilradicalCoinvariants hC hB Y))
      (Q.compactOppositeNilradicalInvariants hC hB (Ydual)) := by
  let d := finiteDual (Q.compactOppositeNilradicalCoinvariantCoaction hC hB Y) hB
  have e : Representations.finiteDualSubalgebraInvariantComodule hB Y (N) (cN)
      (Q.compactOppositeNilradicalIncl_colinear hC hB) =
      Q.compactOppositeNilradicalInvariantCoaction hC hB (Ydual) := by
    unfold Representations.finiteDualSubalgebraInvariantComodule
      contragredientInvariantComodule compactOppositeNilradicalInvariantCoaction
    congr 1
    exact (Representations.finiteDual_coaction hB Y).symm
  exact homAlongCoaction (rfl : d = d) e
    (Representations.finiteDualSubalgebraInvariantsHom hB Y (N) (cN)
      (Q.compactOppositeNilradicalIncl_colinear hC hB))

@[simp] theorem compactOppositeFiniteDualInvariantsHom_toLinearMap :
    letI := finiteDual (Q.compactOppositeNilradicalCoinvariantCoaction hC hB Y) hB
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Ydual)
    (Q.compactOppositeFiniteDualInvariantsHom hC hB Y).toLinearMap =
      (Q.compactOppositeFiniteDualInvariantsEquiv hC hB Y).toLinearMap := rfl

end FiniteDual

variable {Y' : Representations.{u} (Q.compactOppositeParabolicPair hC hB)}

/-- An isomorphism of actual compact opposite-parabolic modules restricts to nilradical invariants. -/
def compactOppositeNilradicalInvariantsIsoEquiv (e : Y ≅ Y') :
    Q.compactOppositeNilradicalInvariants hC hB Y ≃ₗ[ℂ]
      Q.compactOppositeNilradicalInvariants hC hB Y' :=
  actionInvariantEquiv (Y.action.toLinearMap.comp (iN).toLinearMap)
    (Y'.action.toLinearMap.comp (iN).toLinearMap)
    (Representations.forgetLinear.mapIso e).toLinearEquiv
    (fun x v ↦ (Representations.morphism_intertwines e.hom).1 ((iN) x) v)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of an actual module isomorphism to nilradical invariants is colinear. -/
def compactOppositeNilradicalInvariantsIsoHom (e : Y ≅ Y') :
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB Y
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB Y'
    Hom ℂ B (Q.compactOppositeNilradicalInvariants hC hB Y)
      (Q.compactOppositeNilradicalInvariants hC hB Y') :=
  actionInvariantEquivHom (Y.action.toLinearMap.comp (iN).toLinearMap)
    (Y'.action.toLinearMap.comp (iN).toLinearMap) (cN) Y.coaction Y'.coaction hB
    (Q.coefficient_atPoint hC hB Y) (Q.coefficient_atPoint hC hB Y')
    (Representations.forgetLinear.mapIso e).toLinearEquiv
    (fun x v ↦ (Representations.morphism_intertwines e.hom).1 ((iN) x) v)
    (Representations.morphism_intertwines e.hom).2.symm

@[simp] theorem compactOppositeNilradicalInvariantsIsoHom_toLinearMap (e : Y ≅ Y') :
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB Y
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB Y'
    (Q.compactOppositeNilradicalInvariantsIsoHom hC hB Y e).toLinearMap =
      (Q.compactOppositeNilradicalInvariantsIsoEquiv hC hB Y e).toLinearMap := rfl

section CompactType

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
local notation "TM" => Representations.restrictCompact (Q.compactLiePairRestriction hC) T
local notation "ResO" => Representations.restrictLieFunctor
  (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
  (Q.compactOppositeParabolicPair_inclusion hC hB) (Q.compactOppositeParabolicPair_adjoint hC hB)

local instance oppositeCoinvariantCompactTypeFinite : FiniteDimensional ℂ (TM).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- The prescribed compact type restricted to the compact opposite parabolic. -/
abbrev compactOppositeTypeCoefficient : Representations.{u} (O) := Functor.obj (ResO) (TM)

/-- The restriction of the actual compact contragredient, in the order used by bottom-layer induction. -/
abbrev compactOppositeTypeDualCoefficient : Representations.{u} (O) :=
  Functor.obj (ResO) (Representations.finiteDualModule hB (TM))

local notation "U" => Q.compactOppositeTypeCoefficient hC hB T
local notation "Udual" => Q.compactOppositeTypeDualCoefficient hC hB T

local instance oppositeCoinvariantRestrictedTypeFinite : FiniteDimensional ℂ (U).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- The existing restriction-contragredient isomorphism for the prescribed actual compact type. -/
def compactOppositeTypeDualIso : (Udual) ≅ Representations.finiteDualModule hB (U) :=
  Representations.restrictLieFiniteDualIso
    (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
    (Q.compactOppositeParabolicPair_inclusion hC hB) (Q.compactOppositeParabolicPair_adjoint hC hB)
    hB (TM)

/-- Dual nilradical coinvariants identify with invariants of the prescribed restricted contragredient. -/
def compactOppositeTypeCoinvariantDualEquiv :
    Module.Dual ℂ (Q.CompactOppositeNilradicalCoinvariants hC hB (U)) ≃ₗ[ℂ]
      Q.compactOppositeNilradicalInvariants hC hB (Udual) :=
  (Q.compactOppositeFiniteDualInvariantsEquiv hC hB (U)).trans
    (Q.compactOppositeNilradicalInvariantsIsoEquiv hC hB (Representations.finiteDualModule hB (U))
      (Q.compactOppositeTypeDualIso hC hB T).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The prescribed restricted contragredient comparison retains the actual rational compact actions. -/
def compactOppositeTypeCoinvariantDualHom :
    letI := finiteDual (Q.compactOppositeNilradicalCoinvariantCoaction hC hB (U)) hB
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Udual)
    Hom ℂ B (Module.Dual ℂ (Q.CompactOppositeNilradicalCoinvariants hC hB (U)))
      (Q.compactOppositeNilradicalInvariants hC hB (Udual)) := by
  letI := finiteDual (Q.compactOppositeNilradicalCoinvariantCoaction hC hB (U)) hB
  letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Representations.finiteDualModule hB (U))
  letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Udual)
  exact (Q.compactOppositeNilradicalInvariantsIsoHom hC hB (Representations.finiteDualModule hB (U))
    (Q.compactOppositeTypeDualIso hC hB T).symm).comp
      (Q.compactOppositeFiniteDualInvariantsHom hC hB (U))

@[simp] theorem compactOppositeTypeCoinvariantDualHom_toLinearMap :
    letI := finiteDual (Q.compactOppositeNilradicalCoinvariantCoaction hC hB (U)) hB
    letI := Q.compactOppositeNilradicalInvariantCoaction hC hB (Udual)
    (Q.compactOppositeTypeCoinvariantDualHom hC hB T).toLinearMap =
      (Q.compactOppositeTypeCoinvariantDualEquiv hC hB T).toLinearMap := rfl

end CompactType

end ClassicalFPP.ProperThetaStableParabolic
