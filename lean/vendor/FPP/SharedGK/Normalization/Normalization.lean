import SharedGK.Modules.Basic
import ClassicalFPP.LieRestrictionCoinduction

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

open Representations

local notation "N" => Q.normalizedParabolic
private abbrev leviModules := Representations.{u} Q.leviPair
private abbrev coinducedObject (Z : Q.leviModules) := Q.normalizedCoinduced.{u, u, u} Z
local notation "C" => coinducedObject Q
local notation "Levi" => leviModules Q

/-- Twisting by the determinant line preserves maps of Levi modules. -/
def determinantMap {Z W : Levi} (f : Z ⟶ W) : Q.normalizedLevi Z ⟶ Q.normalizedLevi W := by
  let F := linearMap f
  refine ofMap F ⟨?_, ?_⟩
  · intro x v
    change Z.V at v
    change F (Q.leviDeterminantTwist Z.action x v) =
      Q.leviDeterminantTwist W.action x (F v)
    have h : F (Z.action x v) = W.action x (F v) :=
      (morphism_intertwines f).1 x v
    rw [Q.leviDeterminantTwist_apply, Q.leviDeterminantTwist_apply, map_add, map_smul, h]
  · let s := RationalComodule.shift Z.V Q.determinantCharacter
    let t := RationalComodule.shift W.V Q.determinantCharacter
    rw [normalizedLevi_coact, normalizedLevi_coact]
    change (t.comp W.coact).comp F = (F.rTensor B).comp (s.comp Z.coact)
    rw [LinearMap.comp_assoc, show W.coact.comp F = (F.rTensor B).comp Z.coact from
      (morphism_intertwines f).2, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    congr 1
    change (TensorProduct.map LinearMap.id _).comp (TensorProduct.map F LinearMap.id) =
      (TensorProduct.map F LinearMap.id).comp (TensorProduct.map LinearMap.id _)
    apply TensorProduct.ext'
    intro a b
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]

/-- Determinant twisting in coordinates. -/
def determinantFunctor : Levi ⥤ Levi where
  obj := Q.normalizedLevi
  map := determinantMap Q
  map_id _ := Representations.hom_ext rfl
  map_comp _ _ := Representations.hom_ext rfl

instance : (determinantFunctor Q).Additive where
  map_add := by intros; exact Representations.hom_ext rfl

abbrev parabolicInflationFunctor : Levi ⥤ Representations.{u} Q.parabolicPair :=
  restrictLieFunctor Q.projection Q.parabolic_projection_inclusion Q.projection_rational

abbrev oppositeInflationFunctor : Levi ⥤ Representations.{u} Q.oppositePair :=
  restrictLieFunctor Q.oppositeLeviProjection Q.opposite_projection_inclusion
    Q.oppositeLeviProjection_rational

abbrev lieCoinductionFunctor : Representations.{u} Q.parabolicPair ⥤ Representations.{u} Q.ambientPair :=
  RationalCoinduction.lieCoinductionFunctor Q.q Q.ambientPair Q.parabolicPair
    Q.ambient_preservesBracket Q.parabolic_adjoint Q.parabolic_inclusion

abbrev oppositeInductionFunctor : Representations.{u} Q.oppositePair ⥤ Representations.{u} Q.ambientPair :=
  RationalInduction.lieInductionFunctor Q.oppositeParabolic Q.ambientPair Q.oppositePair
    Q.ambient_preservesBracket Q.oppositePair_adjoint Q.opposite_inclusion
    Q.ambient_adjoint_differential

/-- The opposite-parabolic construction, functorial also on maps of inducing modules. -/
abbrev normalizedInductionFunctor : Levi ⥤ Representations.{u} Q.ambientPair :=
  determinantFunctor Q ⋙ oppositeInflationFunctor Q ⋙ oppositeInductionFunctor Q

theorem normalizedInductionFunctor_obj (Z : Levi) :
    (normalizedInductionFunctor Q).obj Z = Q.oppositeInducedPair (Q.normalizedLevi Z) := rfl

/-- The induced morphism after inflation to the parabolic. -/
abbrev normalizedParabolicMap {Z W : Levi} (f : Z ⟶ W) : N Z ⟶ N W :=
  (Q.parabolicInflationFunctor).map (Q.determinantMap f)

end ClassicalFPP.ProperThetaStableParabolic
