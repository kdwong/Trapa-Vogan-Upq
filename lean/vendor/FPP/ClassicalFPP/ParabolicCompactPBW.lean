import ClassicalFPP.ParabolicEnvelopingAction
import ClassicalFPP.ParabolicComparison

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private abbrev augmentationToLevi : U Q.oppositeRadical →ₐ[ℂ] U Q.l :=
  (Algebra.ofId ℂ (U Q.l)).comp
    (UniversalEnvelopingAlgebra.lift ℂ (0 : Q.oppositeRadical →ₗ⁅ℂ⁆ ℂ))

private theorem projection_mul_augmentation (a : U Q.q) (b : U Q.oppositeRadical) :
    Q.envelopingProjection (inc Q.q.incl a * inc Q.oppositeRadical.incl b) =
      inc Q.projection a * Q.augmentationToLevi b := by
  rw [ParabolicPBW.projection_mul]
  change _ = inc Q.projection a * algebraMap ℂ (U Q.l) _
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rfl

private theorem projectionTensor_mul (x : U Q.q ⊗[ℂ] B) (y : U Q.oppositeRadical ⊗[ℂ] B) :
    Q.envelopingProjection.rTensor B
      ((inc Q.q.incl).toLinearMap.rTensor B x * (inc Q.oppositeRadical.incl).toLinearMap.rTensor B y) =
    (inc Q.projection).toLinearMap.rTensor B x * Q.augmentationToLevi.toLinearMap.rTensor B y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [map_add, add_mul, hx, hz]
  | tmul a c =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, mul_add, hy, hz]
    | tmul b d =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, Q.projection_mul_augmentation]

private theorem augmentation_rational (b : U Q.oppositeRadical) :
    Q.augmentationToLevi.toLinearMap.rTensor B (Q.oppositeRadicalEnvelopingCoaction.coact b) =
      Q.augmentationToLevi b ⊗ₜ[ℂ] (1 : B) := by
  let d := EnvelopingCoaction.algebraMap Q.oppositeRadicalCoaction Q.oppositeRadical_preservesBracket
  let J : U Q.l →ₐ[ℂ] U Q.l ⊗[ℂ] B := Algebra.TensorProduct.includeLeft
  have h : (Algebra.TensorProduct.map Q.augmentationToLevi (AlgHom.id ℂ B)).comp d =
      J.comp Q.augmentationToLevi := by
    apply EnvelopingCoaction.algHom_ext_ι
    intro x
    have hz : Q.augmentationToLevi.toLinearMap.comp (ι : Q.oppositeRadical →ₗ⁅ℂ⁆ U Q.oppositeRadical).toLinearMap = 0 := by
      apply LinearMap.ext
      intro X
      simp [augmentationToLevi]
    change Q.augmentationToLevi.toLinearMap.rTensor B (d (ι x)) =
      Q.augmentationToLevi (ι x) ⊗ₜ[ℂ] (1 : B)
    have hz' := LinearMap.congr_fun hz x
    rw [EnvelopingCoaction.algebraMap_ι, ← LinearMap.rTensor_comp_apply, hz]
    change Q.augmentationToLevi (ι x) = 0 at hz'
    rw [hz', LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
  exact DFunLike.congr_fun h b

set_option backward.isDefEq.respectTransparency false in
/-- The relative PBW projection intertwines the rational compact Levi
coactions on the two enveloping algebras. -/
theorem envelopingProjection_rational :
    (Q.envelopingProjection.rTensor B).comp Q.ambientEnvelopingCoaction.coact =
      Q.leviEnvelopingCoaction.coact.comp Q.envelopingProjection := by
  let D := EnvelopingCoaction.algebraMap Q.ambientPair.adjoint Q.ambient_preservesBracket
  let E := EnvelopingCoaction.algebraMap Q.leviPair.adjoint Q.levi_preservesBracket
  have hp := EnvelopingCoaction.natural Q.parabolicPair.adjoint Q.parabolic_preservesBracket
    Q.ambientPair.adjoint Q.ambient_preservesBracket Q.q.incl Q.parabolic_adjoint
  have hm := EnvelopingCoaction.natural Q.oppositeRadicalCoaction Q.oppositeRadical_preservesBracket
    Q.ambientPair.adjoint Q.ambient_preservesBracket Q.oppositeRadical.incl Q.oppositeRadical_adjoint
  have hr := EnvelopingCoaction.natural Q.parabolicPair.adjoint Q.parabolic_preservesBracket
    Q.leviPair.adjoint Q.levi_preservesBracket Q.projection Q.projection_rational
  have hE (b : U Q.oppositeRadical) :
      E (Q.augmentationToLevi b) = Q.augmentationToLevi b ⊗ₜ[ℂ] (1 : B) := by
    let c := UniversalEnvelopingAlgebra.lift ℂ (0 : Q.oppositeRadical →ₗ⁅ℂ⁆ ℂ) b
    change E (algebraMap ℂ (U Q.l) c) = algebraMap ℂ (U Q.l) c ⊗ₜ[ℂ] (1 : B)
    rw [E.commutes, Algebra.TensorProduct.algebraMap_apply]
  apply LinearMap.ext
  intro u
  obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv Q.q Q.oppositeRadical
    Q.isCompl_parabolic_oppositeRadical).surjective u
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [LieSubalgebra.mulEquiv_tmul]
    have ep := LinearMap.congr_fun hp a
    have em := LinearMap.congr_fun hm b
    have er := LinearMap.congr_fun hr a
    change (inc Q.q.incl).toLinearMap.rTensor B (Q.parabolicEnvelopingCoaction.coact a) =
      D (inc Q.q.incl a) at ep
    change (inc Q.oppositeRadical.incl).toLinearMap.rTensor B (Q.oppositeRadicalEnvelopingCoaction.coact b) =
      D (inc Q.oppositeRadical.incl b) at em
    change (inc Q.projection).toLinearMap.rTensor B (Q.parabolicEnvelopingCoaction.coact a) =
      E (inc Q.projection a) at er
    change Q.envelopingProjection.rTensor B (D (inc Q.q.incl a * inc Q.oppositeRadical.incl b)) =
      E (Q.envelopingProjection (inc Q.q.incl a * inc Q.oppositeRadical.incl b))
    have eD := map_mul D (inc Q.q.incl a) (inc Q.oppositeRadical.incl b)
    have eE := map_mul E (inc Q.projection a) (Q.augmentationToLevi b)
    rw [eD, ← ep, ← em, Q.projectionTensor_mul, er, Q.augmentation_rational,
      Q.projection_mul_augmentation, eE, hE]

end ClassicalFPP.ProperThetaStableParabolic
