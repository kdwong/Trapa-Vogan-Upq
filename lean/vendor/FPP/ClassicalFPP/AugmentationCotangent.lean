import ClassicalFPP.InvariantCoefficientDifferentials
import LanglandsLean.AlgebraicGeometry.HopfCotangent
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
open scoped TensorProduct

namespace ClassicalFPP

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

local notation "𝔪" => hopfAugmentationIdeal ℂ B
local notation "L" => AlgebraicGroupLieAlgebra ℂ B
local notation "C" => Ideal.Cotangent (hopfAugmentationIdeal ℂ B)

local instance : Algebra B ℂ := counitAlgebra ℂ B
local instance : IsScalarTower ℂ B ℂ :=
  IsScalarTower.of_algebraMap_eq' (Bialgebra.counitAlgHom ℂ B).comp_algebraMap.symm

/-- On the augmentation ideal, the existing augmentation class is the ordinary cotangent class. -/
theorem hopfAugmentationClass_of_mem (x : 𝔪) :
    hopfAugmentationClass ℂ B x = (𝔪).toCotangent x := by
  change (𝔪).toCotangent ⟨(x : B) - algebraMap ℂ B (Coalgebra.counit (x : B)), _⟩ = _
  apply congrArg (𝔪).toCotangent
  apply Subtype.ext
  change (x : B) - algebraMap ℂ B (Coalgebra.counit (R := ℂ) (x : B)) = (x : B)
  rw [show Coalgebra.counit (R := ℂ) (x : B) = 0 from x.property, map_zero, sub_zero]

/-- The original invariant derivations are dual to the cotangent space at the identity. -/
def tangentCotangentEquiv : (L) ≃ₗ[ℂ] Module.Dual ℂ (C) :=
  (identityDerivationEquivLeftInvariant ℂ B).symm.trans (hopfDerivationEquivDualCotangent ℂ B)

/-- The existing cotangent duality evaluates the original tangent functional. -/
theorem tangentCotangentEquiv_augmentationClass (D : L) (a : B) :
    tangentCotangentEquiv D (hopfAugmentationClass ℂ B a) = tangentFunctional B D a := by
  let d := (identityDerivationEquivLeftInvariant ℂ B).symm D
  let e := hopfCotangentEquiv ℂ B
  let f : B ⊗[ℂ] (C) →ₗ[B] ℂ := d.liftKaehlerDifferential.comp e.symm.toLinearMap
  let φ := hopfDerivationEquivDualCotangent ℂ B d
  have hf (t : B ⊗[ℂ] (C)) :
      f t = φ (TensorProduct.lid ℂ (C) ((Coalgebra.counit (R := ℂ)).rTensor (C) t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b x =>
      change f (b ⊗ₜ[ℂ] x) = φ (Coalgebra.counit (R := ℂ) b • x)
      rw [map_smul]
      have he : b ⊗ₜ[ℂ] x = b • ((1 : B) ⊗ₜ[ℂ] x) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul]
      rfl
  have hn (t : B ⊗[ℂ] B) :
      (Coalgebra.counit (R := ℂ)).rTensor (C)
          (TensorProduct.map LinearMap.id (hopfAugmentationClass ℂ B) t) =
        (hopfAugmentationClass ℂ B).lTensor ℂ
          ((Coalgebra.counit (R := ℂ)).rTensor B t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c => rfl
  have hd : f (e (KaehlerDifferential.D ℂ B a)) = d a := by
    change d.liftKaehlerDifferential (e.symm (e (KaehlerDifferential.D ℂ B a))) = d a
    rw [e.symm_apply_apply, Derivation.liftKaehlerDifferential_comp_D]
  have h := hf (e (KaehlerDifferential.D ℂ B a))
  rw [hd] at h
  rw [show e (KaehlerDifferential.D ℂ B a) =
      TensorProduct.map LinearMap.id (hopfAugmentationClass ℂ B) (Coalgebra.comul a)
      from hopfCotangentEquiv_D ℂ B a,
    hn, Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul,
    TensorProduct.lid_tmul, one_smul] at h
  change tangentCotangentEquiv D (hopfAugmentationClass ℂ B a) = d a
  exact h.symm

/-- The original tangent functionals detect the square of the augmentation ideal. -/
theorem mem_augmentation_sq_iff (a : B) (ha : a ∈ 𝔪) :
    a ∈ (𝔪) ^ 2 ↔ ∀ D : L, tangentFunctional B D a = 0 := by
  rw [← (𝔪).toCotangent_eq_zero ⟨a, ha⟩, ← hopfAugmentationClass_of_mem ⟨a, ha⟩,
    ← Module.forall_dual_apply_eq_zero_iff ℂ]
  constructor
  · intro h D
    exact (tangentCotangentEquiv_augmentationClass D a).symm.trans (h (tangentCotangentEquiv D))
  · intro h φ
    obtain ⟨D, rfl⟩ := tangentCotangentEquiv.surjective φ
    exact (tangentCotangentEquiv_augmentationClass D a).trans (h D)

/-- A finite-dimensional original tangent algebra has finite-dimensional cotangent space. -/
theorem finiteDimensional_augmentationCotangent [FiniteDimensional ℂ (L)] :
    FiniteDimensional ℂ (C) := by
  letI : FiniteDimensional ℂ (Module.Dual ℂ (C)) := tangentCotangentEquiv.finiteDimensional
  exact (Module.finite_dual_iff ℂ).mp inferInstance

namespace CartanPair

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

include P in
/-- Cotangent finite-dimensionality follows from the original Cartan-pair inclusion. -/
theorem finiteDimensional_compactAugmentationCotangent :
    FiniteDimensional ℂ (hopfAugmentationIdeal ℂ (ℂ ⊗[ℝ] A₀)).Cotangent := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact finiteDimensional_augmentationCotangent

end CartanPair
end ClassicalFPP
