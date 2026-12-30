import ClassicalFPP.ProductRationalTensorDifferential
import ClassicalFPP.ProductRationalCompactTypes

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

private theorem atPoint_corestrict {B C U : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup U] [Module ℂ U] (c : TauCeti.Comodule ℂ B U)
    (f : B →ₐc[ℂ] C) (p : C →ₐ[ℂ] ℂ) (u : U) :
    atPoint p (letI := c; Corestrict (M := U) f.toCoalgHom) u =
      atPoint (p.comp f.toAlgHom) c u := by
  let _ := c
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id f.toCoalgHom.toLinearMap (c.coact u)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {U V Z : Type*} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation of the actual rational external tensor action. -/
theorem productRationalTensor_atPoint
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (p : (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) (u : U) (v : V) :
    atPoint p (productRationalTensor c₁ c₂) (u ⊗ₜ[ℂ] v) =
      atPoint (p.comp (productCoordinateInl A₁ A₂).toAlgHom) c₁ u ⊗ₜ[ℂ]
        atPoint (p.comp (productCoordinateInr A₁ A₂).toAlgHom) c₂ v := by
  let _ := c₁
  let _ := c₂
  let d₁ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) U :=
    Corestrict (M := U) (productCoordinateInl A₁ A₂).toCoalgHom
  let d₂ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) V :=
    Corestrict (M := V) (productCoordinateInr A₁ A₂).toCoalgHom
  have ht := atPoint_tensor (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) p d₁ d₂ u v
  have h₁ := atPoint_corestrict (B := ℂ ⊗[ℝ] A₁) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    c₁ (productCoordinateInl A₁ A₂) p u
  have h₂ := atPoint_corestrict (B := ℂ ⊗[ℝ] A₂) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    c₂ (productCoordinateInr A₁ A₂) p v
  exact ht.trans (congrArg₂ (fun x : U => fun y : V => x ⊗ₜ[ℂ] y) h₁ h₂)

variable {G H : Type*} [Group G] [Group H]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem tensor_hom_of_point_equiv
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    (c : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z)
    (E : Representation.Equiv
      (Representation.tprod (((pointRepresentation c₁).comp ε₁).comp (MonoidHom.fst G H))
        (((pointRepresentation c₂).comp ε₂).comp (MonoidHom.snd G H)))
      ((pointRepresentation c).comp (productPointHom A₁ A₂ ε₁ ε₂))) :
    letI := productRationalTensor c₁ c₂; letI := c
    ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U ⊗[ℂ] V) Z,
      Function.Bijective F := by
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let d := productRationalTensor c₁ c₂
  let _ := d
  let _ := c
  have hsep := productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂
  let f : Representation.IntertwiningMap ((pointRepresentation d).comp ε)
      ((pointRepresentation c).comp ε) := ⟨E.toLinearEquiv.toLinearMap, by
    rintro ⟨k, l⟩
    apply TensorProduct.ext'
    intro u v
    change E.toLinearEquiv (atPoint (ε (k, l)).ofConv d (u ⊗ₜ[ℂ] v)) =
      atPoint (ε (k, l)).ofConv c (E.toLinearEquiv (u ⊗ₜ[ℂ] v))
    have hp := productRationalTensor_atPoint c₁ c₂ (ε (k, l)).ofConv u v
    rw [productPointHom_comp_inl, productPointHom_comp_inr] at hp
    rw [hp, E.toLinearEquiv_apply, E.toLinearEquiv_apply]
    exact E.toIntertwiningMap.isIntertwining _ _ (k, l) (u ⊗ₜ[ℂ] v)⟩
  let F := (restrictionHomEquiv ε hsep d c).symm f
  exact ⟨F, E.toLinearEquiv.bijective⟩

/-- Every rational compact type of the product is rationally isomorphic
to an external tensor product of rational factor compact types. -/
theorem productCompactType_rational_tensor_isomorphism
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ : CompactType (A₁ ⊗[ℝ] A₂)) :
    ∃ (τ₁ : CompactType A₁) (τ₂ : CompactType A₂),
      letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ),
        Function.Bijective F := by
  obtain ⟨τ₁, τ₂, ⟨E⟩⟩ := productCompactType_rational_externalTensor ε₁ ε₂ h₁ h₂ τ
  have hh := tensor_hom_of_point_equiv (A₁ := A₁) (A₂ := A₂) (G := G) (H := H)
    (U := Fin τ₁.dim → ℂ) (V := Fin τ₂.dim → ℂ) (Z := Fin τ.dim → ℂ)
  have hh := hh ε₁ ε₂ h₁ h₂
  have hh := hh τ₁.action τ₂.action τ.action
  exact ⟨τ₁, τ₂, hh E⟩

/-- Every pair of rational factor compact types has a rational product
compact type with its actual external tensor coaction. -/
theorem exists_productCompactType_rational_tensor_isomorphism
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) :
    ∃ τ : CompactType (A₁ ⊗[ℝ] A₂),
      letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ),
        Function.Bijective F := by
  obtain ⟨τ, ⟨E⟩⟩ := exists_productCompactType ε₁ ε₂ h₁ h₂ τ₁ τ₂
  have hh := tensor_hom_of_point_equiv (A₁ := A₁) (A₂ := A₂) (G := G) (H := H)
    (U := Fin τ₁.dim → ℂ) (V := Fin τ₂.dim → ℂ) (Z := Fin τ.dim → ℂ)
  have hh := hh ε₁ ε₂ h₁ h₂
  have hh := hh τ₁.action τ₂.action τ.action
  exact ⟨τ, hh E.symm⟩

end ClassicalFPP
