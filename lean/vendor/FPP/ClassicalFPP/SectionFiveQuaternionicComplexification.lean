import ClassicalFPP.SectionFiveQuaternionicRealForm
import ClassicalFPP.SectionSixUnitaryComplexification
import Mathlib.RingTheory.Flat.Basic

/-! Complexification of the signature symplectic real Lie algebra. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Matrix LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ
local notation "H[" ε "]" => doubledRealForm (Matrix.diagonal ε)

private def quaternionicComplexMatrixMap (ε : I → ℝ) :
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) →ₗ⁅ℂ⁆ Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  (unitaryComplexificationMap H[ε]).comp (complexificationLieHom (quaternionicRealUnitaryIncl ε))

private theorem quaternionicComplexMatrixMap_tmul (ε : I → ℝ) (c : ℂ)
    (X : quaternionicSymplecticRealLie ε) :
    quaternionicComplexMatrixMap ε (c ⊗ₜ[ℝ] X) = c • X.val.val := by
  change unitaryComplexificationMap H[ε]
    ((quaternionicRealUnitaryIncl ε).toLinearMap.baseChange ℂ (c ⊗ₜ[ℝ] X)) = _
  rw [LinearMap.baseChange_tmul, unitaryComplexificationMap_tmul]
  rfl

private theorem quaternionicComplexMatrixMap_mem (ε : I → ℝ)
    (z : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :
    quaternionicComplexMatrixMap ε z ∈ LieAlgebra.Symplectic.sp I ℂ := by
  induction z using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (LieAlgebra.Symplectic.sp I ℂ).zero_mem
  | add x y hx hy => simpa only [map_add] using (LieAlgebra.Symplectic.sp I ℂ).add_mem hx hy
  | tmul c X =>
    rw [quaternionicComplexMatrixMap_tmul]
    exact (LieAlgebra.Symplectic.sp I ℂ).smul_mem c X.val.property

def quaternionicSymplecticComplexificationMap (ε : I → ℝ) :
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) →ₗ⁅ℂ⁆ g where
  toLinearMap := (quaternionicComplexMatrixMap ε).toLinearMap.codRestrict _
    (quaternionicComplexMatrixMap_mem ε)
  map_lie' := Subtype.ext ((quaternionicComplexMatrixMap ε).map_lie _ _)

@[simp] theorem quaternionicSymplecticComplexificationMap_tmul (ε : I → ℝ) (c : ℂ)
    (X : quaternionicSymplecticRealLie ε) :
    quaternionicSymplecticComplexificationMap ε (c ⊗ₜ[ℝ] X) = c • (X : g) :=
  Subtype.ext (quaternionicComplexMatrixMap_tmul ε c X)

theorem quaternionicSymplecticComplexificationMap_bijective
    (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    Function.Bijective (quaternionicSymplecticComplexificationMap ε) := by
  constructor
  · have hi : Function.Injective (complexificationLieHom (quaternionicRealUnitaryIncl ε)) := by
      change Function.Injective ((quaternionicRealUnitaryIncl ε).toLinearMap.baseChange ℂ)
      rw [LinearMap.baseChange_eq_ltensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (quaternionicRealUnitaryIncl_injective ε)
    intro x y h
    apply hi
    apply (unitaryComplexificationMap_bijective H[ε] (quaternionicSignatureForm_star ε)
      (quaternionicSignatureForm_square ε hε)).1
    exact congrArg (fun X : g ↦ X.val) h
  · intro X
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] quaternionicSymplecticRealPart ε hε X +
      Complex.I ⊗ₜ[ℝ] quaternionicSymplecticImagPart ε hε X, ?_⟩
    rw [map_add, quaternionicSymplecticComplexificationMap_tmul,
      quaternionicSymplecticComplexificationMap_tmul, one_smul]
    exact quaternionicSymplectic_parts ε hε X

def quaternionicSymplecticComplexification (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1) :
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) ≃ₗ⁅ℂ⁆ g :=
  LieEquiv.ofBijective (quaternionicSymplecticComplexificationMap ε)
    (quaternionicSymplecticComplexificationMap_bijective ε hε)

theorem quaternionicSymplecticComplexification_conjugation
    (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (z : ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :
    (quaternionicSymplecticComplexification ε hε
      (complexificationConjugation (quaternionicSymplecticRealLie ε) z)).val =
        unitarySignatureConjugation H[ε] (quaternionicSymplecticComplexification ε hε z).val := by
  change (quaternionicSymplecticComplexificationMap ε
    (complexificationConjugation (quaternionicSymplecticRealLie ε) z)).val =
      unitarySignatureConjugation H[ε] (quaternionicSymplecticComplexificationMap ε z).val
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    change (0 : Matrix (I ⊕ I) (I ⊕ I) ℂ) = unitarySignatureConjugation H[ε] 0
    exact (map_zero _).symm
  | add x y hx hy =>
    simp only [map_add]
    change (quaternionicSymplecticComplexificationMap ε
      (complexificationConjugation _ x)).val + (quaternionicSymplecticComplexificationMap ε
      (complexificationConjugation _ y)).val = unitarySignatureConjugation H[ε]
      ((quaternionicSymplecticComplexificationMap ε x).val +
        (quaternionicSymplecticComplexificationMap ε y).val)
    rw [map_add, hx, hy]
  | tmul c X =>
    rw [complexificationConjugation_tmul, quaternionicSymplecticComplexificationMap_tmul,
      quaternionicSymplecticComplexificationMap_tmul]
    change (star c) • X.val.val = unitarySignatureConjugation H[ε] (c • X.val.val)
    rw [map_smulₛₗ, (unitarySignatureConjugation_fixed_iff H[ε]
      (quaternionicSignatureForm_square ε hε) X.val.val).mpr X.property]
    rfl

end ClassicalFPP.SectionFive
