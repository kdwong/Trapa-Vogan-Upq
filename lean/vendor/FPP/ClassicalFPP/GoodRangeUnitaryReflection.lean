import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.ParabolicPairConjugation
import ClassicalFPP.HermitianSignature
import ClassicalFPP.SignatureCharacterTransfer

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (X : Representations P) (γ : PairConjugation P)

/-- Hermitian invariance for an algebraic pair with a specified real conjugation. -/
structure InvariantHermitianForm where
  toForm : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ
  hermitian : toForm.IsSymm
  lieInvariant : ∀ x v w, toForm (X.action x v) w = toForm v (-X.action (γ.lie x) w)
  compactInvariant : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) v w,
    toForm (atPoint (γ.coordinate.point p).ofConv X.coaction v) (atPoint p.ofConv X.coaction w) =
      toForm v w

/-- Infinitesimal unitarizability is the existence of a positive definite invariant form. -/
def IsUnitarizable : Prop :=
  ∃ H : X.InvariantHermitianForm γ, ∀ v : X.V, v ≠ 0 → 0 < (H.toForm v v).re

/-- The zero negative signature character certifies infinitesimal unitarizability. -/
theorem isUnitarizable_of_zero_negative_character (H : X.InvariantHermitianForm γ)
    {ι : Type*} [DecidableEq ι] (S : ι → Submodule ℂ X.V)
    [∀ i, FiniteDimensional ℂ (S i)] (hS : DirectSum.IsInternal S)
    (horth : ∀ i j, i ≠ j → ∀ (v : S i) (w : S j), H.toForm v.val w.val = 0)
    (d : ∀ i, HermitianSignatureDecomposition H.toForm (S i))
    (hneg : (fun i ↦ (Module.finrank ℂ (d i).negative : ℤ)) = 0) :
    X.IsUnitarizable γ := by
  refine ⟨H, positiveDefinite_of_signature_eq_dimension H.toForm S hS horth d fun i ↦ ?_⟩
  have he := congrFun hneg i
  change (Module.finrank ℂ (d i).negative : ℤ) = 0 at he
  have hd := Submodule.finrank_add_eq_of_isCompl (d i).complement
  unfold HermitianSignatureDecomposition.signature
  omega

/-- If the negative character of an invariant form is transported to zero in an
independent family, the form on the inducing module is positive definite. -/
theorem isUnitarizable_of_transferred_negative_character (H : X.InvariantHermitianForm γ)
    {ι J K : Type*} [DecidableEq ι] [Fintype J]
    (S : ι → Submodule ℂ X.V) [∀ i, FiniteDimensional ℂ (S i)] (hS : DirectSum.IsInternal S)
    (horth : ∀ i j, i ≠ j → ∀ (v : S i) (w : S j), H.toForm v.val w.val = 0)
    (d : ∀ i, HermitianSignatureDecomposition H.toForm (S i))
    (c : J → ℤ) (χL : J → ι → ℤ) (χK : J → K → ℤ)
    (hind : LinearIndependent ℤ χK)
    (hL : (fun i ↦ (Module.finrank ℂ (d i).negative : ℤ)) = ∑ j, c j • χL j)
    (hK : (∑ j, c j • χK j) = 0) :
    X.IsUnitarizable γ := by
  apply isUnitarizable_of_zero_negative_character X γ H S hS horth d
  rw [hL]
  by_contra hne
  exact signature_component_ne_zero_of_independent c χL χK hind hne hK

end ClassicalFPP.Representations

namespace ClassicalFPP.CartanPair

open LieAlgebra Langlands.RealCoveringGroups

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation] (hP : P.AdjointDefinedOverReal)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => realLieConjugation g₀
local notation "δ" => CoordinateConjugation.complexification A₀

/-- The conjugation of the algebraic pair defined by the real Cartan data. -/
def pairCoordinatesConjugation : PairConjugation P.pairCoordinates where
  coordinate := δ
  lie := κ
  involutive := complexificationConjugation_involutive g₀
  bracket := (complexificationConjugation g₀).map_lie
  adjoint p x := by
    have h := congrArg (LinearMap.tensorComponent ((δ).point p).ofConv.toLinearMap) (hP x)
    rw [(δ).tensorComponent_congr, (δ).functional_point, (δ).point_involutive p] at h
    exact h.symm
  inclusion D := by
    apply LieDerivation.injective_ad_of_center_eq_bot (R := ℂ)
      (LieAlgebra.center_eq_bot (R := ℂ) (L := 𝔤))
    ext x
    have h := congrArg (LinearMap.tensorComponent (tangentFunctional A D)) (hP x)
    rw [(δ).tensorComponent_congr, (δ).functional_tangent] at h
    let _ := P.adjoint
    change TauCeti.Comodule.coactComponent (tangentFunctional A D) (κ x) =
      κ (TauCeti.Comodule.coactComponent (tangentFunctional A ((δ).tangent D)) x) at h
    rw [P.adjoint_differential, P.adjoint_differential] at h
    have hi (y : 𝔤) : κ (κ y) = y := complexificationConjugation_involutive g₀ y
    have had (a : 𝔤) : LieDerivation.ad ℂ 𝔤 a x = ⁅a, x⁆ :=
      (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply (R := ℂ) a) x).trans
        (LieAlgebra.ad_apply ℂ 𝔤 a x)
    have hl (a y : 𝔤) : κ ⁅a, y⁆ = ⁅κ a, κ y⁆ :=
      (complexificationConjugation g₀).map_lie a y
    calc
      _ = ⁅κ (P.inclusion D), x⁆ := had _
      _ = ⁅P.inclusion ((δ).tangent D), x⁆ := by
        apply (κ).injective
        rw [hl, hi, h]
      _ = _ := (had _).symm

end ClassicalFPP.CartanPair

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hP : P.AdjointDefinedOverReal)

local notation "I" => Q.rightCohomologicalInduction
local notation "γL" => Q.leviPairConjugation hP

/-- The strict good-range converse, stated for the normalized algebraic derived functor. -/
def GoodRangeReflectsUnitarizability : Prop :=
  ∀ (Z : Representations.{u} Q.leviPair) (lam : Module.Dual ℂ Q.C.h),
    Z.IsHarishChandra → Z.IsIrreducible → Q.HasLeviInfinitesimalCharacter Z lam →
    (∀ β, 0 < Q.shiftedPairing lam β) →
    (I Q.degree Z).IsUnitarizable (P.pairCoordinatesConjugation hP) → Z.IsUnitarizable γL

/-- Reflection of unitarizability implies preservation of nonunitarizability
under the same strict good-range hypotheses. -/
theorem goodRange_nonunitarizable_of_reflection
    (hreflect : Q.GoodRangeReflectsUnitarizability hP)
    (Z : Representations.{u} Q.leviPair) (lam : Module.Dual ℂ Q.C.h)
    (hHC : Z.IsHarishChandra) (hZ : Z.IsIrreducible)
    (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (hgood : ∀ β, 0 < Q.shiftedPairing lam β)
    (hZnu : ¬ Z.IsUnitarizable γL) :
    ¬ (I Q.degree Z).IsUnitarizable (P.pairCoordinatesConjugation hP) :=
  fun hU ↦ hZnu (hreflect Z lam hHC hZ hχ hgood hU)

end ClassicalFPP.ProperThetaStableParabolic
