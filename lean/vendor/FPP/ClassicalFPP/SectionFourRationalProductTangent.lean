import ClassicalFPP.ProductRationalTensorDifferential

noncomputable section
open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A rational representation transported along a coordinate homomorphism. -/
@[instance_reducible] def transportedRationalCoaction {B C U : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ B U) (f : B →ₐc[ℂ] C) :
    TauCeti.Comodule ℂ C U :=
  letI := d
  Corestrict (M := U) f.toCoalgHom

theorem transportedRationalCoaction_tangent {B C U : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ B U) (f : B →ₐc[ℂ] C)
    (T : AlgebraicGroupLieAlgebra ℂ C) (u : U) :
    (letI := transportedRationalCoaction d f;
      coactComponent (tangentFunctional C T) u) =
    (letI := d;
      coactComponent (tangentFunctional B (coordinateTangentMap f T)) u) := by
  let _ := d
  let _ := transportedRationalCoaction d f
  rw [coactComponent_apply]
  change LinearMap.tensorComponent (tangentFunctional C T)
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (d.coact u)) = _
  rw [LinearMap.tensorComponent_map]
  change LinearMap.tensorComponent ((tangentFunctional C T).comp f.toCoalgHom.toLinearMap)
    (d.coact u) = _
  rw [← coordinateTangentMap_functional f T]
  rfl

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The actual external tensor representation after a coordinate homomorphism. -/
@[instance_reducible] def transportedProductRationalTensor
    {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ V)
    (f : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] B) :
    TauCeti.Comodule ℂ B (U ⊗[ℂ] V) :=
  transportedRationalCoaction (productRationalTensor d₁ d₂) f

theorem productRationalTensor_tangent
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ V)
    (T : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))) (u : U) (v : V) :
    (letI := productRationalTensor d₁ d₂;
      coactComponent (tangentFunctional _ T) (u ⊗ₜ[ℂ] v)) =
    (letI := d₁;
      coactComponent (tangentFunctional _ (coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInl A₁ A₂) T)) u) ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] (letI := d₂;
      coactComponent (tangentFunctional _ (coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInr A₁ A₂) T)) v) := by
  let _ := transportedRationalCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d₁ (productCoordinateInl A₁ A₂)
  let _ := transportedRationalCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d₂ (productCoordinateInr A₁ A₂)
  have ht := differential_tensor (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) T u v
  rw [transportedRationalCoaction_tangent (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d₁
      (productCoordinateInl A₁ A₂) T u,
    transportedRationalCoaction_tangent (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) d₂
      (productCoordinateInr A₁ A₂) T v] at ht
  exact ht

/-- The differential on the transported tensor is the sum of the two
actual factor differentials. -/
theorem transportedProductRationalTensor_tangent
    {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ V)
    (f : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐc[ℂ] B)
    (T : AlgebraicGroupLieAlgebra ℂ B) (u : U) (v : V) :
    (letI := transportedProductRationalTensor d₁ d₂ f;
      coactComponent (tangentFunctional B T) (u ⊗ₜ[ℂ] v)) =
    (letI := d₁;
      coactComponent (tangentFunctional _
        (coordinateTangentMap (f.comp (productCoordinateInl A₁ A₂)) T)) u) ⊗ₜ[ℂ] v +
      u ⊗ₜ[ℂ] (letI := d₂;
      coactComponent (tangentFunctional _
        (coordinateTangentMap (f.comp (productCoordinateInr A₁ A₂)) T)) v) := by
  rw [transportedRationalCoaction_tangent (productRationalTensor d₁ d₂) f T,
    productRationalTensor_tangent]
  have h₁ : coordinateTangentMap (f.comp (productCoordinateInl A₁ A₂)) T =
      coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productCoordinateInl A₁ A₂) (coordinateTangentMap f T) := by
    apply tangentFunctional_injective
    ext a
    rw [coordinateTangentMap_functional, coordinateTangentMap_functional,
      coordinateTangentMap_functional]
    rfl
  have h₂ : coordinateTangentMap (f.comp (productCoordinateInr A₁ A₂)) T =
      coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        (productCoordinateInr A₁ A₂) (coordinateTangentMap f T) := by
    apply tangentFunctional_injective
    ext a
    rw [coordinateTangentMap_functional, coordinateTangentMap_functional,
      coordinateTangentMap_functional]
    rfl
  rw [h₁, h₂]

/-- A rational linear map preserves every tangent equation. -/
theorem rationalLinearMap_tangent {B W Z : Type*}
    [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    (d : TauCeti.Comodule ℂ B W) (d' : TauCeti.Comodule ℂ B Z)
    (F : W →ₗ[ℂ] Z)
    (hF : (TensorProduct.map F LinearMap.id).comp d.coact = d'.coact.comp F)
    (T : AlgebraicGroupLieAlgebra ℂ B) (w : W) :
    (letI := d'; coactComponent (tangentFunctional B T) (F w)) =
      F (letI := d; coactComponent (tangentFunctional B T) w) := by
  change LinearMap.tensorComponent (tangentFunctional B T) (d'.coact (F w)) = _
  have h := LinearMap.congr_fun hF w
  simp only [LinearMap.comp_apply] at h
  rw [← h, LinearMap.tensorComponent_map, LinearMap.comp_id]
  rfl

end ClassicalFPP.SectionFour
