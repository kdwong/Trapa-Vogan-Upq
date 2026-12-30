import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.ExternalTensorMultiplicities

noncomputable section

open Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

private theorem occurs_of_source_equiv {G U V Z : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ G U}
    {σ : Representation ℂ G V} {π : Representation ℂ G Z}
    (E : ρ.Equiv σ) : Occurs σ π → Occurs ρ π := by
  rintro ⟨f, hf⟩
  refine ⟨f.comp E.toIntertwiningMap, fun he => hf ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨u, rfl⟩ := E.toLinearEquiv.surjective v
  exact DFunLike.congr_fun he u

private theorem occurs_source_equiv_iff {G U V Z : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ G U}
    {σ : Representation ℂ G V} (E : ρ.Equiv σ) (π : Representation ℂ G Z) :
    Occurs σ π ↔ Occurs ρ π :=
  ⟨occurs_of_source_equiv E, occurs_of_source_equiv E.symm⟩

/-- Separating compact points preserve and reflect rational occurrence. -/
theorem compactType_occurs_iff_point_occurs {A K W : Type*}
    [CommRing A] [HopfAlgebra ℝ A] [Group K] [AddCommGroup W] [Module ℂ W]
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (τ : CompactType A) (c : RationalRepresentation A W) :
    τ.Occurs c ↔ Occurs ((pointRepresentation τ.action).comp ε)
      ((pointRepresentation c).comp ε) := by
  let _ := τ.action
  let _ := c
  let E := restrictionHomEquiv ε hε τ.action c
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨E f, fun hz => hf ?_⟩
    have he : f = 0 := E.injective (hz.trans E.map_zero.symm)
    exact congrArg TauCeti.Comodule.Hom.toLinearMap he
  · rintro ⟨f, hf⟩
    refine ⟨E.symm f, fun hz => hf ?_⟩
    have he : E.symm f = 0 := by
      apply TauCeti.Comodule.Hom.toLinearMap_injective
      exact hz
    exact E.symm.injective (he.trans E.symm.map_zero.symm)

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {G H U V : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation identifies the actual rational product action with the
external tensor product of the factor point representations. -/
theorem productRationalTensor_pointRepresentation
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V) :
    (pointRepresentation (productRationalTensor c₁ c₂)).comp
        (productPointHom A₁ A₂ ε₁ ε₂) =
      Representation.tprod (((pointRepresentation c₁).comp ε₁).comp (MonoidHom.fst G H))
        (((pointRepresentation c₂).comp ε₂).comp (MonoidHom.snd G H)) := by
  apply MonoidHom.ext
  rintro ⟨k, l⟩
  apply TensorProduct.ext'
  intro u v
  change atPoint (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv
      (productRationalTensor c₁ c₂) (u ⊗ₜ[ℂ] v) =
    atPoint (ε₁ k).ofConv c₁ u ⊗ₜ[ℂ] atPoint (ε₂ l).ofConv c₂ v
  have ht := productRationalTensor_atPoint c₁ c₂
    (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv u v
  rw [productPointHom_comp_inl, productPointHom_comp_inr] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Occurrence of an actual rational product compact type is equivalent
to occurrence of both of its rational factors. -/
theorem occurs_productRationalTensor_iff
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) (τ : CompactType (A₁ ⊗[ℝ] A₂))
    (F : letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ))
    (hF : Function.Bijective F)
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V) :
    τ.Occurs (productRationalTensor c₁ c₂) ↔ τ₁.Occurs c₁ ∧ τ₂.Occurs c₂ := by
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let c := productRationalTensor τ₁.action τ₂.action
  let d := productRationalTensor c₁ c₂
  let _ := c
  let _ := τ.action
  have hsep := productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂
  let f := restrictionHomEquiv ε hsep c τ.action F
  let E : Representation.Equiv ((pointRepresentation c).comp ε)
      ((pointRepresentation τ.action).comp ε) :=
    Representation.Equiv.mk (LinearEquiv.ofBijective F.toLinearMap hF) (fun k => f.2 k)
  have hτ := compactType_occurs_iff_point_occurs ε hsep τ d
  have hτ₁ := compactType_occurs_iff_point_occurs ε₁ h₁ τ₁ c₁
  have hτ₂ := compactType_occurs_iff_point_occurs ε₂ h₂ τ₂ c₂
  refine hτ.trans ((occurs_source_equiv_iff E ((pointRepresentation d).comp ε)).trans ?_)
  have hc := productRationalTensor_pointRepresentation (U := Fin τ₁.dim → ℂ)
    (V := Fin τ₂.dim → ℂ) ε₁ ε₂ τ₁.action τ₂.action
  have hd := productRationalTensor_pointRepresentation (U := U) (V := V) ε₁ ε₂ c₁ c₂
  rw [hc, hd]
  exact (occurs_externalTensor_iff ((pointRepresentation τ₁.action).comp ε₁)
    ((pointRepresentation τ₂.action).comp ε₂) ((pointRepresentation c₁).comp ε₁)
    ((pointRepresentation c₂).comp ε₂)).trans (and_congr hτ₁.symm hτ₂.symm)

end ClassicalFPP
