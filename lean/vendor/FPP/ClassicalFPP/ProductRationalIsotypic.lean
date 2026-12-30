import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.ProductFirstLevel

noncomputable section

open Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

/-- A bijective rational morphism gives an equivalence on every point family. -/
def pointEquivOfBijectiveRationalHom {B K U V : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V)
    (F : letI := c; letI := d; TauCeti.Comodule.Hom ℂ B U V)
    (hF : Function.Bijective F) :
    Representation.Equiv ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε) := by
  let _ := c
  let _ := d
  refine Representation.Equiv.mk (LinearEquiv.ofBijective F.toLinearMap hF) ?_
  intro k
  apply LinearMap.ext
  intro u
  exact (atPoint_natural (ε k).ofConv F.toLinearMap F.map_coact u).symm

/-- Evaluation preserves the diagonal rational tensor action. -/
theorem pointRepresentation_tensor {B K U V : Type*}
    [CommRing B] [HopfAlgebra ℂ B] [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (ε : K →* WithConv (B →ₐ[ℂ] ℂ))
    (c : TauCeti.Comodule ℂ B U) (d : TauCeti.Comodule ℂ B V) :
    letI := c; letI := d
    (pointRepresentation (TauCeti.Comodule.tensor ℂ B U V)).comp ε =
      Representation.tprod ((pointRepresentation c).comp ε) ((pointRepresentation d).comp ε) := by
  let _ := c
  let _ := d
  apply MonoidHom.ext
  intro k
  apply TensorProduct.ext'
  intro u v
  exact atPoint_tensor (B := B) (ε k).ofConv c d u v

private theorem isotypic_le_of_source_equiv {G U V Z : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ G U}
    {σ : Representation ℂ G V} (E : ρ.Equiv σ) (π : Representation ℂ G Z) :
    isotypic σ π ≤ isotypic ρ π := by
  rintro z ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (isotypic ρ π).zero_mem
  | add t s ht hs => simpa only [map_add] using (isotypic ρ π).add_mem ht hs
  | tmul f v =>
    refine ⟨(f.comp E.toIntertwiningMap) ⊗ₜ[ℂ] E.toLinearEquiv.symm v, ?_⟩
    change f (E.toLinearEquiv (E.toLinearEquiv.symm v)) = f v
    exact congrArg f (E.toLinearEquiv.apply_symm_apply v)

/-- Equivalent compact types determine the same full isotypic subspace. -/
theorem isotypic_source_equiv_eq {G U V Z : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ G U}
    {σ : Representation ℂ G V} (E : ρ.Equiv σ) (π : Representation ℂ G Z) :
    isotypic σ π = isotypic ρ π :=
  le_antisymm (isotypic_le_of_source_equiv E π) (isotypic_le_of_source_equiv E.symm π)

/-- Restriction to separating compact points preserves the full rational isotypic space. -/
theorem compactType_isotypic_eq_point_isotypic {A K W : Type*}
    [CommRing A] [HopfAlgebra ℝ A] [Group K] [AddCommGroup W] [Module ℂ W]
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (τ : CompactType A) (c : RationalRepresentation A W) :
    τ.isotypic c = isotypic ((pointRepresentation τ.action).comp ε)
      ((pointRepresentation c).comp ε) :=
  ((restriction_isotypic (B := ℂ ⊗[ℝ] A) ε hε τ.action c).trans (τ.evaluation_range c)).symm

universe u

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  {G H U V : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Tensors of full factor-isotypic vectors belong to the full isotypic
space of the corresponding actual rational product compact type. -/
theorem tmul_mem_rational_isotypic_product
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) (τ : CompactType (A₁ ⊗[ℝ] A₂))
    (F : letI := productRationalTensor τ₁.action τ₂.action; letI := τ.action
      TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
        ((Fin τ₁.dim → ℂ) ⊗[ℂ] (Fin τ₂.dim → ℂ)) (Fin τ.dim → ℂ))
    (hF : Function.Bijective F)
    (c₁ : RationalRepresentation A₁ U) (c₂ : RationalRepresentation A₂ V)
    {u : U} {v : V} (hu : u ∈ τ₁.isotypic c₁) (hv : v ∈ τ₂.isotypic c₂) :
    u ⊗ₜ[ℂ] v ∈ τ.isotypic (productRationalTensor c₁ c₂) := by
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  let c := productRationalTensor τ₁.action τ₂.action
  let d := productRationalTensor c₁ c₂
  have hsep := productPointHom_separating A₁ A₂ ε₁ ε₂ h₁ h₂
  let E := pointEquivOfBijectiveRationalHom (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    ε c τ.action F hF
  have hτ := compactType_isotypic_eq_point_isotypic ε hsep τ d
  have hs := hτ.trans (isotypic_source_equiv_eq E ((pointRepresentation d).comp ε))
  have hc := productRationalTensor_pointRepresentation (U := Fin τ₁.dim → ℂ)
    (V := Fin τ₂.dim → ℂ) ε₁ ε₂ τ₁.action τ₂.action
  have hd := productRationalTensor_pointRepresentation (U := U) (V := V) ε₁ ε₂ c₁ c₂
  rw [hc, hd] at hs
  have hu' : u ∈ isotypic ((pointRepresentation τ₁.action).comp ε₁)
      ((pointRepresentation c₁).comp ε₁) :=
    (compactType_isotypic_eq_point_isotypic ε₁ h₁ τ₁ c₁) ▸ hu
  have hv' : v ∈ isotypic ((pointRepresentation τ₂.action).comp ε₂)
      ((pointRepresentation c₂).comp ε₂) :=
    (compactType_isotypic_eq_point_isotypic ε₂ h₂ τ₂ c₂) ▸ hv
  have ht := tmul_mem_isotypic_externalTensor ((pointRepresentation τ₁.action).comp ε₁)
    ((pointRepresentation τ₂.action).comp ε₂) ((pointRepresentation c₁).comp ε₁)
    ((pointRepresentation c₂).comp ε₂) hu' hv'
  exact hs.symm ▸ ht

end ClassicalFPP
