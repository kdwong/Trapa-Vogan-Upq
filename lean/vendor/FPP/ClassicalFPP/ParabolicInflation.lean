import ClassicalFPP.ParabolicEnvelopingAction

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Representations

variable {B g h : Type*} [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [R : P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]

/-- Pullback along an equivariant Lie homomorphism compatible with the
fixed compact Lie algebra. -/
def inflate (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor B).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (Z : Representations Q) : Representations P :=
  Representations.ofCoefficients (Z.V) (Z.action.comp p)
    (Z.coaction) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · let _ := Z.coaction
      intro D
      have h := congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ h ↦ f D) hp
      change Z.action (p (P.inclusion D)) =
        (TauCeti.Comodule.coactComponent (tangentFunctional B D))
      rw [show p (P.inclusion D) = Q.inclusion D from h]
      exact Z.differential D
    · let _ := Z.coaction
      let _ := P.adjoint
      let _ := Q.adjoint
      let _ := tensor ℂ B g Z.V
      let _ := tensor ℂ B h Z.V
      obtain ⟨a, hAction⟩ := Z.covariance
      let f : Hom ℂ B g h := ⟨p.toLinearMap, ha⟩
      refine ⟨a.comp (Hom.tensorMap f (Hom.id ℂ B Z.V)), ?_⟩
      apply TensorProduct.ext'
      intro x v
      change a.toLinearMap (p x ⊗ₜ[ℂ] v) = Z.action (p x) v
      rw [hAction]
      rfl

@[simp] theorem inflate_coaction (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor B).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (Z : Representations Q) : (inflate p hp ha Z).coaction = Z.coaction :=
  R.action_injective (action_coaction (inflate p hp ha Z))

@[simp] theorem inflate_coact (p : g →ₗ⁅ℂ⁆ h) (hp : p.comp P.inclusion = Q.inclusion)
    (ha : (p.toLinearMap.rTensor B).comp P.adjoint.coact = Q.adjoint.coact.comp p.toLinearMap)
    (Z : Representations Q) : (inflate p hp ha Z).coact = Z.coact :=
  congrArg (fun d : TauCeti.Comodule ℂ B Z.V ↦ d.coact) (inflate_coaction p hp ha Z)

end Representations

namespace ProperThetaStableParabolic

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

abbrev leviInOpposite : Q.l →ₗ⁅ℂ⁆ Q.oppositeParabolic :=
  LieSubalgebra.inclusion (show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔
    Q.oppositeRadical.toSubmodule from le_sup_left)

private abbrev radicalInOpposite : Q.oppositeRadical →ₗ⁅ℂ⁆ Q.oppositeParabolic :=
  LieSubalgebra.inclusion (show Q.oppositeRadical.toSubmodule ≤ Q.l.toSubmodule ⊔
    Q.oppositeRadical.toSubmodule from le_sup_right)

theorem oppositeLeviProjection_levi (X : Q.l) :
    Q.oppositeLeviProjection (Q.leviInOpposite X) = X :=
  Q.oppositeLeviProjection_apply _ X 0 (by change (X : 𝔤) = (X : 𝔤) + (0 : 𝔤); simp)

private theorem oppositeLeviProjection_radical (X : Q.oppositeRadical) :
    Q.oppositeLeviProjection (Q.radicalInOpposite X) = 0 :=
  Q.oppositeLeviProjection_apply _ 0 X (by change (X : 𝔤) = (0 : 𝔤) + (X : 𝔤); simp)

/-- The Levi projection of the opposite parabolic respects the restricted
rational compact Levi action. -/
theorem oppositeLeviProjection_rational :
    (Q.oppositeLeviProjection.toLinearMap.rTensor B).comp Q.oppositePair.adjoint.coact =
      Q.leviPair.adjoint.coact.comp Q.oppositeLeviProjection.toLinearMap := by
  let j := Q.leviInOpposite.toLinearMap
  let k := Q.radicalInOpposite.toLinearMap
  let p := Q.oppositeLeviProjection.toLinearMap
  let i := Q.oppositeParabolic.incl.toLinearMap
  have hL : (j.rTensor B).comp Q.leviPair.adjoint.coact = Q.oppositePair.adjoint.coact.comp j :=
    coact_inclusion _ _ Q.ambientPair.adjoint.coact j i Subtype.val_injective
      Q.levi_adjoint Q.oppositePair_adjoint
  have hN : (k.rTensor B).comp Q.oppositeRadicalCoaction.coact = Q.oppositePair.adjoint.coact.comp k :=
    coact_inclusion _ _ Q.ambientPair.adjoint.coact k i Subtype.val_injective
      Q.oppositeRadical_adjoint Q.oppositePair_adjoint
  have hj (X : Q.l) : p (j X) = X := Q.oppositeLeviProjection_levi X
  have hk (X : Q.oppositeRadical) : p (k X) = 0 := Q.oppositeLeviProjection_radical X
  have epj : p.comp j = LinearMap.id := LinearMap.ext hj
  have epk : p.comp k = 0 := LinearMap.ext hk
  apply LinearMap.ext
  intro x
  obtain ⟨L, N, e⟩ := Q.exists_opposite_split x
  have h : x = j L + k N := Subtype.ext e
  have h₁ := LinearMap.congr_fun hL L
  have h₂ := LinearMap.congr_fun hN N
  change (p.rTensor B) (Q.oppositePair.adjoint.coact x) = Q.leviPair.adjoint.coact (p x)
  simp only [LinearMap.comp_apply] at h₁ h₂
  rw [h, map_add, map_add, ← h₁, ← h₂, map_add,
    ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, epj, epk]
  simp only [LinearMap.rTensor_id_apply, LinearMap.rTensor_zero, LinearMap.zero_apply,
    add_zero, hk, hj]

theorem opposite_projection_inclusion :
    Q.oppositeLeviProjection.comp Q.oppositePair.inclusion = Q.leviPair.inclusion := by
  apply LieHom.ext
  intro D
  exact Q.oppositeLeviProjection_levi (Q.leviPair.inclusion D)

theorem parabolic_projection_inclusion :
    Q.projection.comp Q.parabolicPair.inclusion = Q.leviPair.inclusion := by
  apply LieHom.ext
  intro D
  have h : Q.parabolicPair.inclusion D =
      (LieSubalgebra.inclusion Q.levi_le_parabolic) (Q.leviPair.inclusion D) := by
    apply Subtype.ext
    exact congrArg (fun f : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ 𝔤 ↦ f D)
      (Q.parabolic_inclusion.trans Q.levi_inclusion.symm)
  change Q.projection (Q.parabolicPair.inclusion D) = _
  rw [h, Q.projection_levis]

variable [Q.ambientPair.Presentation]

/-- Inflation along the Levi projection on each of the two parabolics. -/
abbrev inflateOpposite (Z : Representations.{v} Q.leviPair) : Representations.{v} Q.oppositePair :=
  Representations.inflate Q.oppositeLeviProjection Q.opposite_projection_inclusion
    Q.oppositeLeviProjection_rational Z

abbrev inflateParabolic (Z : Representations.{v} Q.leviPair) : Representations.{v} Q.parabolicPair :=
  Representations.inflate Q.projection Q.parabolic_projection_inclusion Q.projection_rational Z

end ProperThetaStableParabolic
end ClassicalFPP
