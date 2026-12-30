import ClassicalFPP.ParabolicCoordinateConjugation
import ClassicalFPP.ParabolicInductionComparison
import ClassicalFPP.PairHermitianDual
import Mathlib.Algebra.Lie.AdjointAction.Derivation

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B) (hP : P.AdjointDefinedOverReal)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => realLieConjugation g₀
local notation "γ" => CoordinateConjugation.complexification A₀
local notation "δ" => Q.compactLeviCoordinateConjugation hP

private theorem ambientCoaction_map (x : 𝔤) :
    Q.ambientPair.adjoint.coact x =
      (Q.restriction.toAlgHom.toLinearMap.lTensor 𝔤) (P.adjoint.coact x) := by
  let _ := P.adjoint
  rw [Q.ambient_adjoint, corestrict_coact_apply]
  rfl

private theorem ambientAdjoint_conjugate (x : 𝔤) :
    Q.ambientPair.adjoint.coact (κ x) =
      TensorProduct.congr κ (δ).equiv (Q.ambientPair.adjoint.coact x) := by
  rw [ambientCoaction_map, hP, ambientCoaction_map]
  generalize P.adjoint.coact x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul x a =>
    simp only [TensorProduct.congr_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    change κ x ⊗ₜ[ℂ] Q.restriction ((γ).equiv a) =
      κ x ⊗ₜ[ℂ] (δ).equiv (Q.restriction a)
    rw [Q.compactLeviCoordinateConjugation_apply hP]

private theorem ambientPoint_conjugate (p : WithConv (B →ₐ[ℂ] ℂ)) (x : 𝔤) :
    κ (atPoint p.ofConv Q.ambientPair.adjoint x) =
      atPoint ((δ).point p).ofConv Q.ambientPair.adjoint (κ x) := by
  have he := congrArg (LinearMap.tensorComponent ((δ).point p).ofConv.toLinearMap)
    (Q.ambientAdjoint_conjugate hP x)
  rw [(δ).tensorComponent_congr, (δ).functional_point, (δ).point_involutive p] at he
  exact he.symm

private theorem ambientInclusion_conjugate (D : AlgebraicGroupLieAlgebra ℂ B) :
    κ (Q.ambientPair.inclusion D) = Q.ambientPair.inclusion ((δ).tangent D) := by
  apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ)
    (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))
  ext x
  have he := congrArg (LinearMap.tensorComponent (tangentFunctional B D))
    (Q.ambientAdjoint_conjugate hP x)
  rw [(δ).tensorComponent_congr, (δ).functional_tangent] at he
  change LinearMap.tensorComponent (tangentFunctional B D)
      (Q.ambientPair.adjoint.coact (κ x)) =
    κ (LinearMap.tensorComponent (tangentFunctional B ((δ).tangent D))
      (Q.ambientPair.adjoint.coact x)) at he
  have hinv (x : 𝔤) : κ (κ x) = x := complexificationConjugation_involutive g₀ x
  rw [Q.ambient_adjoint_differential, Q.ambient_adjoint_differential] at he
  have had (a : 𝔤) : LieDerivation.ad ℂ 𝔤 a x = ⁅a, x⁆ :=
    (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℂ) a) x).trans
      (LieAlgebra.ad_apply ℂ 𝔤 a x)
  have hl (x y : 𝔤) : κ ⁅x, y⁆ = ⁅κ x, κ y⁆ :=
    (complexificationConjugation g₀).map_lie x y
  calc
    _ = ⁅κ (Q.ambientPair.inclusion D), x⁆ := had _
    _ = ⁅Q.ambientPair.inclusion ((δ).tangent D), x⁆ := by
      apply (κ).injective
      rw [hl, hinv, he]
    _ = _ := (had _).symm

/-- The real form on the ambient Lie algebra and compact Levi. -/
def ambientPairConjugation : PairConjugation Q.ambientPair where
  coordinate := δ
  lie := κ
  involutive := complexificationConjugation_involutive g₀
  bracket := (complexificationConjugation g₀).map_lie
  adjoint := Q.ambientPoint_conjugate hP
  inclusion := Q.ambientInclusion_conjugate hP

private def leviEquiv : Q.l ≃ₛₗ[starRingEnd ℂ] Q.l where
  toFun := Q.leviConjugation
  invFun := Q.leviConjugation
  left_inv := Q.leviConjugation_involutive
  right_inv := Q.leviConjugation_involutive
  map_add' := Q.leviConjugation.map_add
  map_smul' := Q.leviConjugation.map_smulₛₗ

private theorem leviInclusion_atPoint (p : B →ₐ[ℂ] ℂ) (x : Q.l) :
    ((atPoint p Q.leviPair.adjoint x : Q.l) : 𝔤) =
      atPoint p Q.ambientPair.adjoint (x : 𝔤) :=
  (atPoint_natural p Q.l.incl.toLinearMap Q.levi_adjoint x).symm

/-- The same coordinate conjugation and the real form of the Levi Lie algebra. -/
def leviPairConjugation : PairConjugation Q.leviPair where
  coordinate := δ
  lie := Q.leviEquiv
  involutive := Q.leviConjugation_involutive
  bracket x y := Subtype.ext ((complexificationConjugation g₀).map_lie (x : 𝔤) (y : 𝔤))
  adjoint := by
    intro p x
    apply Subtype.ext
    change κ ((atPoint p.ofConv Q.leviPair.adjoint x : Q.l) : 𝔤) =
      ((atPoint ((δ).point p).ofConv Q.leviPair.adjoint (Q.leviEquiv x) : Q.l) : 𝔤)
    rw [Q.leviInclusion_atPoint, Q.leviInclusion_atPoint, Q.ambientPoint_conjugate hP]
    rfl
  inclusion := by
    intro D
    apply Subtype.ext
    have he (E : AlgebraicGroupLieAlgebra ℂ B) :
        (Q.leviPair.inclusion E : 𝔤) = Q.ambientPair.inclusion E :=
      DFunLike.congr_fun Q.levi_inclusion E
    change κ (Q.leviPair.inclusion D : 𝔤) = (Q.leviPair.inclusion ((δ).tangent D) : 𝔤)
    rw [he, he, Q.ambientInclusion_conjugate hP]

end ClassicalFPP.ProperThetaStableParabolic
