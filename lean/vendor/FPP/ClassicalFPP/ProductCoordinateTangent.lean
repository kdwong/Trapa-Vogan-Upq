import ClassicalFPP.TangentHopfQuotient

noncomputable section

open Langlands.LinearAlgebraicGroups
open scoped TensorProduct

namespace ClassicalFPP

variable {A B : Type*} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

local instance coordinateTangentSourceCounitAlgebra : Algebra A ℂ := counitAlgebra ℂ A
local instance coordinateTangentTargetCounitAlgebra : Algebra B ℂ := counitAlgebra ℂ B

private def identityPullback (f : A →ₐc[ℂ] B) :
    AlgebraicGroupLieAlgebra ℂ B →ₗ[ℂ] Derivation ℂ A ℂ where
  toFun D := Derivation.mk' ((tangentFunctional B D).comp f.toCoalgHom.toLinearMap) (by
    intro a b
    change tangentFunctional B D (f (a * b)) =
      Coalgebra.counit a * tangentFunctional B D (f b) +
        Coalgebra.counit b * tangentFunctional B D (f a)
    rw [map_mul, tangentFunctional_mul, CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply]
    ring)
  map_add' D E := by
    ext a
    exact map_add (Coalgebra.counit : B →ₗ[ℂ] ℂ) (D.val (f a)) (E.val (f a))
  map_smul' c D := by
    ext a
    exact map_smul (Coalgebra.counit : B →ₗ[ℂ] ℂ) c (D.val (f a))

private def tangentLinear (f : A →ₐc[ℂ] B) :
    AlgebraicGroupLieAlgebra ℂ B →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ A :=
  (identityDerivationEquivLeftInvariant ℂ A).toLinearMap.comp (identityPullback f)

private theorem tangentLinear_functional (f : A →ₐc[ℂ] B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (a : A) :
    tangentFunctional A (tangentLinear f D) a = tangentFunctional B D (f a) :=
  congrArg (fun d : Derivation ℂ A ℂ => d a)
    ((identityDerivationEquivLeftInvariant ℂ A).symm_apply_apply (identityPullback f D))

private theorem tangentLinear_related (f : A →ₐc[ℂ] B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (a : A) :
    f ((tangentLinear f D).val a) = D.val (f a) := by
  have ht (t : A ⊗[ℂ] A) :
      f (TensorProduct.rid ℂ A (((tangentFunctional B D).comp
        f.toCoalgHom.toLinearMap).lTensor A t)) =
      TensorProduct.rid ℂ B ((tangentFunctional B D).lTensor B
        (TensorProduct.map f.toCoalgHom.toLinearMap f.toCoalgHom.toLinearMap t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply,
        TensorProduct.map_tmul, TensorProduct.rid_tmul, map_smul]
                  rfl
  calc
    f ((tangentLinear f D).val a) =
        TensorProduct.rid ℂ B ((tangentFunctional B D).lTensor B
          (TensorProduct.map f.toCoalgHom.toLinearMap f.toCoalgHom.toLinearMap
            (Coalgebra.comul a))) := ht (Coalgebra.comul a)
    _ = D.val (f a) := by
      have hΔ : TensorProduct.map f.toCoalgHom.toLinearMap f.toCoalgHom.toLinearMap
          (Coalgebra.comul a) = Coalgebra.comul (f a) :=
        CoalgHomClass.map_comp_comul_apply f a
      rw [hΔ]
      exact congrArg (fun d : Derivation ℂ B B => d (f a))
        (extend_evaluateDerivationAtIdentity ℂ B D.val D.property)

/-- The tangent Lie homomorphism used for the product coordinate restrictions
in Corollary 10.2. -/
def coordinateTangentMap (f : A →ₐc[ℂ] B) :
    AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ A where
  toLinearMap := tangentLinear f
  map_lie' {D E} := by
    apply tangentFunctional_injective
    ext a
    change tangentFunctional A (tangentLinear f ⁅D, E⁆) a =
      tangentFunctional A ⁅tangentLinear f D, tangentLinear f E⁆ a
    rw [tangentLinear_functional]
    change Coalgebra.counit (D.val (E.val (f a)) - E.val (D.val (f a))) =
      Coalgebra.counit ((tangentLinear f D).val ((tangentLinear f E).val a) -
        (tangentLinear f E).val ((tangentLinear f D).val a))
    rw [map_sub, map_sub]
    change tangentFunctional B D (E.val (f a)) - tangentFunctional B E (D.val (f a)) =
      tangentFunctional A (tangentLinear f D) ((tangentLinear f E).val a) -
        tangentFunctional A (tangentLinear f E) ((tangentLinear f D).val a)
    rw [tangentLinear_functional, tangentLinear_functional,
      tangentLinear_related, tangentLinear_related]

/-- Differentiation of a coordinate map is precomposition at the identity. -/
theorem coordinateTangentMap_functional (f : A →ₐc[ℂ] B)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional A (coordinateTangentMap f D) =
      (tangentFunctional B D).comp f.toCoalgHom.toLinearMap :=
  LinearMap.ext (tangentLinear_functional f D)

theorem coordinateTangentMap_id :
    coordinateTangentMap (BialgHom.id ℂ A) = LieHom.id := by
  apply LieHom.ext
  intro D
  apply tangentFunctional_injective
  ext a
  change tangentFunctional A (tangentLinear (BialgHom.id ℂ A) D) a =
    tangentFunctional A D a
  rw [tangentLinear_functional]
  rfl

theorem coordinateTangentMap_comp {C : Type*} [CommRing C] [HopfAlgebra ℂ C]
    (f : A →ₐc[ℂ] B) (q : B →ₐc[ℂ] C) :
    coordinateTangentMap (q.comp f) = (coordinateTangentMap f).comp (coordinateTangentMap q) := by
  apply LieHom.ext
  intro D
  apply tangentFunctional_injective
  ext a
  change tangentFunctional A (tangentLinear (q.comp f) D) a =
    tangentFunctional A (tangentLinear f (tangentLinear q D)) a
  rw [tangentLinear_functional, tangentLinear_functional, tangentLinear_functional]
  rfl

theorem coordinateTangentMap_unit_counit :
    coordinateTangentMap ((Bialgebra.unitBialgHom ℂ B).comp
      (Bialgebra.counitBialgHom ℂ A)) = 0 := by
  apply LieHom.ext
  intro D
  apply tangentFunctional_injective
  ext a
  change tangentFunctional A (tangentLinear ((Bialgebra.unitBialgHom ℂ B).comp
    (Bialgebra.counitBialgHom ℂ A)) D) a = Coalgebra.counit (R := ℂ) (0 : A)
  rw [tangentLinear_functional]
  change Coalgebra.counit (D.val (algebraMap ℂ B (Coalgebra.counit a))) =
    Coalgebra.counit (R := ℂ) (0 : A)
  simp

end ClassicalFPP
