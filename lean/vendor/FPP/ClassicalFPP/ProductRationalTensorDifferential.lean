import ClassicalFPP.ProductCompactHighestWeightWitnesses
import ClassicalFPP.RationalTangent

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

@[instance_reducible] def pushCoaction {B C U : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U) (f : B →ₐc[ℂ] C) :
    TauCeti.Comodule ℂ C U :=
  letI := c
  Corestrict (M := U) f.toCoalgHom

private theorem corestrict_component {B C U : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U) (f : B →ₐc[ℂ] C)
    (T : AlgebraicGroupLieAlgebra ℂ C) (u : U) :
    letI := c; letI := pushCoaction c f
    coactComponent (tangentFunctional C T) u =
      coactComponent (tangentFunctional B (coordinateTangentMap f T)) u := by
  let _ := c
  let _ := pushCoaction c f
  rw [coactComponent_apply]
  change LinearMap.tensorComponent (tangentFunctional C T)
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (c.coact u)) = _
  rw [LinearMap.tensorComponent_map]
  change LinearMap.tensorComponent ((tangentFunctional C T).comp f.toCoalgHom.toLinearMap)
    (c.coact u) = _
  rw [← coordinateTangentMap_functional f T]
  rfl

/-- The infinitesimal action on a tensor product of two rational coactions
obtained by corestriction is the sum of the factor actions. -/
theorem pushed_tensor_differential {B₁ B₂ C U V : Type*}
    [CommRing B₁] [HopfAlgebra ℂ B₁] [CommRing B₂] [HopfAlgebra ℂ B₂]
    [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (c₁ : TauCeti.Comodule ℂ B₁ U) (c₂ : TauCeti.Comodule ℂ B₂ V)
    (f₁ : B₁ →ₐc[ℂ] C) (f₂ : B₂ →ₐc[ℂ] C)
    (T : AlgebraicGroupLieAlgebra ℂ C) (u : U) (v : V) :
    letI := c₁; letI := c₂
    letI := pushCoaction c₁ f₁; letI := pushCoaction c₂ f₂
    letI := tensor ℂ C U V
    coactComponent (tangentFunctional C T) (u ⊗ₜ[ℂ] v) =
      coactComponent (tangentFunctional B₁ (coordinateTangentMap f₁ T)) u ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] coactComponent (tangentFunctional B₂ (coordinateTangentMap f₂ T)) v := by
  let _ := c₁
  let _ := c₂
  let _ := pushCoaction c₁ f₁
  let _ := pushCoaction c₂ f₂
  have ht := differential_tensor (B := C) T u v
  rw [corestrict_component c₁ f₁, corestrict_component c₂ f₂] at ht
  exact ht

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The rational external tensor action for the original product coordinate algebra. -/
@[instance_reducible] def productRationalTensor
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V) :
    RationalRepresentation (A₁ ⊗[ℝ] A₂) (U ⊗[ℂ] V) :=
  letI := pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) c₁ (productCoordinateInl A₁ A₂)
  letI := pushCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) c₂ (productCoordinateInr A₁ A₂)
  tensor ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) U V

variable {g h : Type u}
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]

/-- Differentiation of a rational compact action on the original compact Lie algebra. -/
def compactRationalLieAction (P : CartanPair A₁ g) (c : RationalRepresentation A₁ U) :
    P.k →ₗ⁅ℂ⁆ Module.End ℂ U :=
  letI := c
  (lieAction U).comp (compactTangentEquiv P).symm.toLieHom

theorem compactRationalLieAction_tangent (P : CartanPair A₁ g)
    (c : RationalRepresentation A₁ U) (T : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁)) :
    letI := c
    compactRationalLieAction P c (compactTangentEquiv P T) = lieAction U T := by
  let _ := c
  change lieAction U ((compactTangentEquiv P).symm (compactTangentEquiv P T)) = _
  rw [LieEquiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Differentiation of the actual rational product action is the tensor
operator on the original product compact Lie algebra. -/
theorem productRationalTensor_differential (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (x : (productCartanPair P Q).k) :
    compactRationalLieAction (productCartanPair P Q) (productRationalTensor c₁ c₂) x =
      productCompactTensorOperator P Q (compactRationalLieAction P c₁).toLinearMap
        (compactRationalLieAction Q c₂).toLinearMap x := by
  let _ := c₁
  let _ := c₂
  let _ := productRationalTensor c₁ c₂
  obtain ⟨T, rfl⟩ := (compactTangentEquiv (productCartanPair P Q)).surjective x
  have he := productCompactLieEquiv_tangent P Q T
  apply TensorProduct.ext'
  intro u v
  simp only [productCompactTensorOperator, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply]
  change compactRationalLieAction (productCartanPair P Q) (productRationalTensor c₁ c₂)
      (compactTangentEquiv (productCartanPair P Q) T) (u ⊗ₜ[ℂ] v) =
    compactRationalLieAction P c₁
      (productCompactLieEquiv P Q (compactTangentEquiv (productCartanPair P Q) T)).1 u ⊗ₜ[ℂ] v +
    u ⊗ₜ[ℂ] compactRationalLieAction Q c₂
      (productCompactLieEquiv P Q (compactTangentEquiv (productCartanPair P Q) T)).2 v
  simp only [he, compactRationalLieAction_tangent, lieAction_apply]
  have ht := pushed_tensor_differential
    (B₁ := ℂ ⊗[ℝ] A₁) (B₂ := ℂ ⊗[ℝ] A₂) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (U := U) (V := V) c₁ c₂
  have ht := ht (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
  exact ht T u v

end ClassicalFPP
