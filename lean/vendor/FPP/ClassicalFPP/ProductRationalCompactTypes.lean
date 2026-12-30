import ClassicalFPP.RationalCompactFactor
import Mathlib.LinearAlgebra.Dual.Lemmas
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorGroupIrreducibility
import TauCeti.Algebra.Coalgebra.Comodule.Corestrict

noncomputable section

open Representation WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP

@[instance_reducible] private def restrictCoaction {C B U : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ C U) (r : C →ₐc[ℂ] B) : TauCeti.Comodule ℂ B U :=
  let _ := c
  Corestrict r.toCoalgHom

private theorem restrictCoaction_atPoint {C B U : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ C U) (r : C →ₐc[ℂ] B) (p : B →ₐ[ℂ] ℂ) (u : U) :
    atPoint p (restrictCoaction c r) u = atPoint (p.comp r.toAlgHom) c u := by
  change LinearMap.tensorComponent p.toLinearMap
    (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (c.coact u)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  rfl

private theorem rational_left_factor
    {C A G H U : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [CommRing A] [HopfAlgebra ℝ A] [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ C U) (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))
    (r : C →ₐc[ℂ] (ℂ ⊗[ℝ] A))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hr : ∀ k, (ε₁ k).ofConv.comp r.toAlgHom = (ε (k, 1)).ofConv)
    (δ : FDRep ℂ G) (η : FDRep ℂ H) [IsIrreducible δ.ρ] [IsIrreducible η.ρ]
    (E : Representation.Equiv
      (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
        (η.ρ.comp (MonoidHom.snd G H))) ((pointRepresentation c).comp ε)) :
    ∃ τ : CompactType A,
      Nonempty (Representation.Equiv ((pointRepresentation τ.action).comp ε₁) δ.ρ) := by
  let : Nontrivial (Representation.asModule η.ρ) := IsSimpleModule.nontrivial ℂ[H] _
  let : Nontrivial η := (Representation.asModuleEquiv η.ρ).symm.toEquiv.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : η)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let d := restrictCoaction c r
  have hd k u : atPoint (ε₁ k).ofConv d u = atPoint (ε (k, 1)).ofConv c u := by
    rw [restrictCoaction_atPoint, hr]
  let f : IntertwiningMap δ.ρ ((pointRepresentation d).comp ε₁) :=
    ⟨E.toLinearEquiv.toLinearMap.comp ((TensorProduct.mk ℂ δ η).flip w), fun k => by
      apply LinearMap.ext
      intro v
      change E.toLinearEquiv (δ.ρ k v ⊗ₜ[ℂ] w) =
        atPoint (ε₁ k).ofConv d (E.toLinearEquiv (v ⊗ₜ[ℂ] w))
      rw [hd, E.toLinearEquiv_apply, E.toLinearEquiv_apply]
      have hk := E.toIntertwiningMap.isIntertwining _ _ (k, 1) (v ⊗ₜ[ℂ] w)
      change E.toIntertwiningMap (δ.ρ k v ⊗ₜ[ℂ] η.ρ 1 w) =
        atPoint (ε (k, 1)).ofConv c (E.toIntertwiningMap (v ⊗ₜ[ℂ] w)) at hk
      simpa only [map_one, Module.End.one_apply] using hk⟩
  have hf : Function.Injective f := by
    intro v v' he
    have ht : v ⊗ₜ[ℂ] w = v' ⊗ₜ[ℂ] w := E.toLinearEquiv.injective he
    have hv := congrArg (LinearMap.tensorComponent φ) ht
    simpa only [LinearMap.tensorComponent_tmul, hφ, one_smul] using hv
  have hτ := exists_compactType_of_injective ε₁ hε₁ d δ.ρ f hf
  exact hτ

private def swappedTensorEquiv
    {G H U : Type*} [Group G] [Group H] [AddCommGroup U] [Module ℂ U]
    (δ : FDRep ℂ G) (η : FDRep ℂ H) (ρ : Representation ℂ (G × H) U)
    (E : Representation.Equiv
      (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
        (η.ρ.comp (MonoidHom.snd G H))) ρ) :
    Representation.Equiv
      (Representation.tprod (η.ρ.comp (MonoidHom.fst H G))
        (δ.ρ.comp (MonoidHom.snd H G)))
      (ρ.comp (MulEquiv.prodComm : H × G ≃* G × H).toMonoidHom) :=
  Representation.Equiv.mk ((TensorProduct.comm ℂ η δ).trans E.toLinearEquiv) (by
    intro p
    apply TensorProduct.ext'
    intro w v
    exact E.toIntertwiningMap.isIntertwining _ _ (p.2, p.1) (v ⊗ₜ[ℂ] w))

private def externalTensorCongr
    {G H V V' W W' : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {ρ₁ : Representation ℂ G V} {π₁ : Representation ℂ G V'}
    {ρ₂ : Representation ℂ H W} {π₂ : Representation ℂ H W'}
    (E₁ : Representation.Equiv ρ₁ π₁) (E₂ : Representation.Equiv ρ₂ π₂) :
    Representation.Equiv
      (Representation.tprod (ρ₁.comp (MonoidHom.fst G H)) (ρ₂.comp (MonoidHom.snd G H)))
      (Representation.tprod (π₁.comp (MonoidHom.fst G H)) (π₂.comp (MonoidHom.snd G H))) :=
  Representation.Equiv.mk (TensorProduct.congr E₁.toLinearEquiv E₂.toLinearEquiv) (by
    intro p
    apply TensorProduct.ext'
    intro v w
    exact congrArg₂ (fun v w => v ⊗ₜ[ℂ] w)
      (E₁.toIntertwiningMap.isIntertwining _ _ p.1 v)
      (E₂.toIntertwiningMap.isIntertwining _ _ p.2 w))

private theorem recover_tensor_factors
    {C A₁ A₂ G H U : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
    [Group G] [Group H] [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ C U) (ε : G × H →* WithConv (C →ₐ[ℂ] ℂ))
    (r₁ : C →ₐc[ℂ] (ℂ ⊗[ℝ] A₁)) (r₂ : C →ₐc[ℂ] (ℂ ⊗[ℝ] A₂))
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (h₁ : ∀ k, (ε₁ k).ofConv.comp r₁.toAlgHom = (ε (k, 1)).ofConv)
    (h₂ : ∀ l, (ε₂ l).ofConv.comp r₂.toAlgHom = (ε (1, l)).ofConv)
    (δ : FDRep ℂ G) (η : FDRep ℂ H) (hδ : IsIrreducible δ.ρ) (hη : IsIrreducible η.ρ)
    (E : Representation.Equiv
      (Representation.tprod (δ.ρ.comp (MonoidHom.fst G H))
        (η.ρ.comp (MonoidHom.snd G H))) ((pointRepresentation c).comp ε)) :
    ∃ (τ₁ : CompactType A₁) (τ₂ : CompactType A₂), Nonempty (Representation.Equiv
      (Representation.tprod (((pointRepresentation τ₁.action).comp ε₁).comp (MonoidHom.fst G H))
        (((pointRepresentation τ₂.action).comp ε₂).comp (MonoidHom.snd G H)))
      ((pointRepresentation c).comp ε)) := by
  letI := hδ
  letI := hη
  have hf₁ := rational_left_factor (C := C) (A := A₁) (G := G) (H := H) (U := U)
    c ε r₁ ε₁ hε₁ h₁ δ η E
  have hf₂ := rational_left_factor (C := C) (A := A₂) (G := H) (H := G) (U := U)
    c (ε.comp (MulEquiv.prodComm : H × G ≃* G × H).toMonoidHom) r₂ ε₂ hε₂ h₂ η δ
    (swappedTensorEquiv δ η ((pointRepresentation c).comp ε) E)
  obtain ⟨τ₁, ⟨E₁⟩⟩ := hf₁
  obtain ⟨τ₂, ⟨E₂⟩⟩ := hf₂
  have ht := (externalTensorCongr E₁ E₂).trans E
  exact ⟨τ₁, τ₂, ⟨ht⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The compact types in Corollary 10.2 are external tensors of rational
compact types of the two factors. -/
theorem productCompactType_rational_externalTensor
    {A₁ A₂ G H : Type*} [CommRing A₁] [HopfAlgebra ℝ A₁]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ : CompactType (A₁ ⊗[ℝ] A₂)) :
    ∃ (τ₁ : CompactType A₁) (τ₂ : CompactType A₂),
      Nonempty (Representation.Equiv
        (Representation.tprod (((pointRepresentation τ₁.action).comp ε₁).comp (MonoidHom.fst G H))
          (((pointRepresentation τ₂.action).comp ε₂).comp (MonoidHom.snd G H)))
        ((pointRepresentation τ.action).comp (productPointHom A₁ A₂ ε₁ ε₂))) := by
  have hfac := productCompactType_externalTensor (A₁ := A₁) (A₂ := A₂)
    (G := G) (H := H) ε₁ ε₂ hε₁ hε₂ τ
  obtain ⟨δ, η, hδ, hη, ⟨E⟩⟩ := hfac
  have h₁ := productPointHom_comp_fst A₁ A₂ (G := G) (H := H) ε₁ ε₂
  have h₂ := productPointHom_comp_snd A₁ A₂ (G := G) (H := H) ε₁ ε₂
  have h := recover_tensor_factors (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (A₁ := A₁) (A₂ := A₂) (G := G) (H := H) (U := Fin τ.dim → ℂ)
  have h := h τ.action
  have h := h (productPointHom A₁ A₂ ε₁ ε₂)
  have h := h (productCoordinateFst A₁ A₂)
  have h := h (productCoordinateSnd A₁ A₂)
  have h := h ε₁ ε₂ hε₁ hε₂
  have h := h h₁ h₂
  have ht := h δ η hδ hη E
  exact ht

@[instance_reducible] private def externalCoaction
    {B₁ B₂ C V W : Type*} [CommRing B₁] [HopfAlgebra ℂ B₁]
    [CommRing B₂] [HopfAlgebra ℂ B₂] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c₁ : TauCeti.Comodule ℂ B₁ V) (c₂ : TauCeti.Comodule ℂ B₂ W)
    (i₁ : B₁ →ₐc[ℂ] C) (i₂ : B₂ →ₐc[ℂ] C) : TauCeti.Comodule ℂ C (V ⊗[ℂ] W) :=
  let _ := restrictCoaction c₁ i₁
  let _ := restrictCoaction c₂ i₂
  tensor ℂ C V W

private theorem externalCoaction_atPoint
    {B₁ B₂ C V W : Type*} [CommRing B₁] [HopfAlgebra ℂ B₁]
    [CommRing B₂] [HopfAlgebra ℂ B₂] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c₁ : TauCeti.Comodule ℂ B₁ V) (c₂ : TauCeti.Comodule ℂ B₂ W)
    (i₁ : B₁ →ₐc[ℂ] C) (i₂ : B₂ →ₐc[ℂ] C) (p : C →ₐ[ℂ] ℂ) (v : V) (w : W) :
    atPoint p (externalCoaction c₁ c₂ i₁ i₂) (v ⊗ₜ[ℂ] w) =
      atPoint (p.comp i₁.toAlgHom) c₁ v ⊗ₜ[ℂ] atPoint (p.comp i₂.toAlgHom) c₂ w := by
  let _ := restrictCoaction c₁ i₁
  let _ := restrictCoaction c₂ i₂
  change atPoint p (tensor ℂ C V W) (v ⊗ₜ[ℂ] w) = _
  rw [atPoint_tensor, restrictCoaction_atPoint, restrictCoaction_atPoint]

/-- Conversely, every pair of rational factor compact types gives a rational
compact type of the product in Corollary 10.2. -/
theorem exists_productCompactType
    {A₁ A₂ G H : Type*} [CommRing A₁] [HopfAlgebra ℝ A₁]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [Group G] [Group H]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv)
    (τ₁ : CompactType A₁) (τ₂ : CompactType A₂) :
    ∃ τ : CompactType (A₁ ⊗[ℝ] A₂), Nonempty (Representation.Equiv
      ((pointRepresentation τ.action).comp (productPointHom A₁ A₂ ε₁ ε₂))
      (Representation.tprod (((pointRepresentation τ₁.action).comp ε₁).comp (MonoidHom.fst G H))
        (((pointRepresentation τ₂.action).comp ε₂).comp (MonoidHom.snd G H)))) := by
  let ρ₁ := (pointRepresentation τ₁.action).comp ε₁
  let ρ₂ := (pointRepresentation τ₂.action).comp ε₂
  let : IsIrreducible ρ₁ := restriction_irreducible ε₁ hε₁ τ₁.action τ₁.simple
  let : IsIrreducible ρ₂ := restriction_irreducible ε₂ hε₂ τ₂.action τ₂.simple
  let σ := Representation.tprod (ρ₁.comp (MonoidHom.fst G H)) (ρ₂.comp (MonoidHom.snd G H))
  let : IsIrreducible σ := Langlands.RealCoveringGroups.irreducible_externalTensorProduct ρ₁ ρ₂
  let d := externalCoaction (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    τ₁.action τ₂.action (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
  let ε := productPointHom A₁ A₂ ε₁ ε₂
  have hd k l v w : atPoint (ε (k, l)).ofConv d (v ⊗ₜ[ℂ] w) = ρ₁ k v ⊗ₜ[ℂ] ρ₂ l w := by
    have ht := externalCoaction_atPoint (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      τ₁.action τ₂.action (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
      (ε (k, l)).ofConv v w
    rw [productPointHom_comp_inl, productPointHom_comp_inr] at ht
    exact ht
  let f : IntertwiningMap σ ((pointRepresentation d).comp ε) := ⟨LinearMap.id, fun p => by
    apply TensorProduct.ext'
    intro v w
    exact (hd p.1 p.2 v w).symm⟩
  have hsep := productPointHom_separating A₁ A₂ (G := G) (H := H) ε₁ ε₂ hε₁ hε₂
  have hτ := exists_compactType_of_injective (A := A₁ ⊗[ℝ] A₂)
    ε hsep d σ f Function.injective_id
  exact hτ

end ClassicalFPP
