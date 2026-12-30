import ClassicalFPP.ProductCoordinateBialgebra
import ClassicalFPP.ProductPairRestrictions
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

section Coactions

variable {C D E V W : Type*} [CommRing C] [Bialgebra ℂ C]
  [CommRing D] [Bialgebra ℂ D] [CommRing E] [Bialgebra ℂ E]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

@[instance_reducible] private def corestrict (c : TauCeti.Comodule ℂ C V)
    (f : C →ₐc[ℂ] D) : TauCeti.Comodule ℂ D V :=
  let _ := c
  Corestrict f.toCoalgHom

private theorem corestrict_coact (c : TauCeti.Comodule ℂ C V) (f : C →ₐc[ℂ] D) :
    (corestrict c f).coact = (f.toCoalgHom.toLinearMap.lTensor V).comp c.coact := by
  let _ := c
  exact corestrictCoact_eq_lTensor f.toCoalgHom

private theorem corestrict_id (c : TauCeti.Comodule ℂ C V) :
    corestrict c (BialgHom.id ℂ C) = c := by
  apply TauCeti.Comodule.ext
  let _ := c
  exact corestrictCoact_id

private theorem corestrict_comp (c : TauCeti.Comodule ℂ C V)
    (f : C →ₐc[ℂ] D) (q : D →ₐc[ℂ] E) :
    corestrict (corestrict c f) q = corestrict c (q.comp f) := by
  apply TauCeti.Comodule.ext
  let _ := c
  exact (corestrictCoact_comp f.toCoalgHom q.toCoalgHom).symm

private theorem corestrict_unit_counit (c : TauCeti.Comodule ℂ C V) :
    corestrict c ((Bialgebra.unitBialgHom ℂ D).comp (Bialgebra.counitBialgHom ℂ C)) =
      (trivial : TauCeti.Comodule ℂ D V) := by
  apply TauCeti.Comodule.ext
  let _ := c
  apply LinearMap.ext
  intro v
  change ((Bialgebra.unitBialgHom ℂ D).toCoalgHom.toLinearMap.comp
    (Coalgebra.counit : C →ₗ[ℂ] ℂ)).lTensor V (c.coact v) = v ⊗ₜ[ℂ] (1 : D)
  rw [LinearMap.lTensor_comp_apply, lTensor_counit_coact, LinearMap.lTensor_tmul]
  change v ⊗ₜ[ℂ] (Bialgebra.unitBialgHom ℂ D) 1 = v ⊗ₜ[ℂ] (1 : D)
  rw [map_one]

private theorem corestrict_product (c : TauCeti.Comodule ℂ C V)
    (d : TauCeti.Comodule ℂ C W) (f : C →ₐc[ℂ] D) :
    corestrict (product c d) f = product (corestrict c f) (corestrict d f) := by
  have hn : (TensorProduct.prodLeft ℂ ℂ V W D).toLinearMap.comp
      (f.toCoalgHom.toLinearMap.lTensor (V × W)) =
      ((f.toCoalgHom.toLinearMap.lTensor V).prodMap
        (f.toCoalgHom.toLinearMap.lTensor W)).comp
          (TensorProduct.prodLeft ℂ ℂ V W C).toLinearMap := by
    apply TensorProduct.ext'
    rintro ⟨v, w⟩ a
    rfl
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro v
  apply (TensorProduct.prodLeft ℂ ℂ V W D).injective
  change (TensorProduct.prodLeft ℂ ℂ V W D)
    (f.toCoalgHom.toLinearMap.lTensor (V × W)
      ((TensorProduct.prodLeft ℂ ℂ V W C).symm (c.coact v.1, d.coact v.2))) =
    (TensorProduct.prodLeft ℂ ℂ V W D) ((TensorProduct.prodLeft ℂ ℂ V W D).symm
      (f.toCoalgHom.toLinearMap.lTensor V (c.coact v.1),
        f.toCoalgHom.toLinearMap.lTensor W (d.coact v.2)))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply] using
    LinearMap.congr_fun hn ((TensorProduct.prodLeft ℂ ℂ V W C).symm (c.coact v.1, d.coact v.2))

end Coactions

private def compactRestrictionOfCoordinate
    {C D L : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [LieRing L] [LieAlgebra ℂ L] (P : GKCoordinates C L) (Q : GKCoordinates D L)
    (f : C →ₐc[ℂ] D)
    (hi : Q.inclusion = P.inclusion.comp (coordinateTangentMap f))
    (ha : Q.adjoint.coact = (f.toCoalgHom.toLinearMap.lTensor L).comp P.adjoint.coact) :
    GKCoordinates.CompactRestriction P Q where
  coordinate := f
  tangent := coordinateTangentMap f
  inclusion_eq := hi
  tangent_eq Y := (coordinateTangentMap_functional f Y).symm
  adjoint_eq := ha

/-- The compact restriction with no change of group or Lie algebra. -/
def GKCoordinates.CompactRestriction.identity
    {C L : Type*} [CommRing C] [HopfAlgebra ℂ C] [LieRing L] [LieAlgebra ℂ L]
    (P : GKCoordinates C L) : GKCoordinates.CompactRestriction P P :=
  compactRestrictionOfCoordinate P P (BialgHom.id ℂ C)
    (by rw [coordinateTangentMap_id, LieHom.comp_id])
    (by rw [← corestrict_coact, corestrict_id])

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g) (Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h)

include Q₁ Q₂ in
/-- The algebraic pair of the literal product in Corollary 10.2. -/
def productPairCoordinates : GKCoordinates (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (g × h) where
  inclusion := (Q₁.inclusion.comp (coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInl A₁ A₂))).prod
    (Q₂.inclusion.comp (coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInr A₁ A₂)))
  adjoint := product (corestrict Q₁.adjoint (productCoordinateInl A₁ A₂))
    (corestrict Q₂.adjoint (productCoordinateInr A₁ A₂))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The first compact restriction of the product pair is canonical. -/
def productPairCoordinates_leftRestriction :
    GKCoordinates.CompactRestriction (productPairCoordinates Q₁ Q₂) (leftProductPair Q₁) := by
  refine compactRestrictionOfCoordinate (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (D := ℂ ⊗[ℝ] A₁) (productPairCoordinates Q₁ Q₂)
    (leftProductPair Q₁) (productCoordinateFst A₁ A₂) ?_ ?_
  ·
    change (LieHom.inl ℂ g h).comp Q₁.inclusion =
      (Q₁.inclusion.comp ((coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInl A₁ A₂)).comp
        (coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₁) (productCoordinateFst A₁ A₂)))).prod
      (Q₂.inclusion.comp ((coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInr A₁ A₂)).comp
        (coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₁) (productCoordinateFst A₁ A₂))))
    rw [← coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₁)
        (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (C := ℂ ⊗[ℝ] A₁)
        (productCoordinateInl A₁ A₂) (productCoordinateFst A₁ A₂),
      ← coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₂)
        (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (C := ℂ ⊗[ℝ] A₁)
        (productCoordinateInr A₁ A₂) (productCoordinateFst A₁ A₂),
      productCoordinateFst_inl A₁ A₂, productCoordinateFst_inr A₁ A₂,
      coordinateTangentMap_id (A := ℂ ⊗[ℝ] A₁),
      coordinateTangentMap_unit_counit (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] A₁)]
    ext Y <;> simp
  ·
    change (product (A := ℂ ⊗[ℝ] A₁) Q₁.adjoint
      (trivial : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₁) h)).coact =
      ((productCoordinateFst A₁ A₂).toCoalgHom.toLinearMap.lTensor (g × h)).comp
        (product (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (corestrict Q₁.adjoint (productCoordinateInl A₁ A₂))
          (corestrict Q₂.adjoint (productCoordinateInr A₁ A₂))).coact
    rw [← corestrict_coact (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (D := ℂ ⊗[ℝ] A₁)
        (V := g × h) (product (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (corestrict Q₁.adjoint (productCoordinateInl A₁ A₂))
          (corestrict Q₂.adjoint (productCoordinateInr A₁ A₂))) (productCoordinateFst A₁ A₂),
      corestrict_product, corestrict_comp, corestrict_comp,
      productCoordinateFst_inl, productCoordinateFst_inr, corestrict_id, corestrict_unit_counit]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The second compact restriction of the product pair is canonical. -/
def productPairCoordinates_rightRestriction :
    GKCoordinates.CompactRestriction (productPairCoordinates Q₁ Q₂) (rightProductPair Q₂) := by
  refine compactRestrictionOfCoordinate (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (D := ℂ ⊗[ℝ] A₂) (productPairCoordinates Q₁ Q₂)
    (rightProductPair Q₂) (productCoordinateSnd A₁ A₂) ?_ ?_
  ·
    change (LieHom.inr ℂ g h).comp Q₂.inclusion =
      (Q₁.inclusion.comp ((coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInl A₁ A₂)).comp
        (coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₂) (productCoordinateSnd A₁ A₂)))).prod
      (Q₂.inclusion.comp ((coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (productCoordinateInr A₁ A₂)).comp
        (coordinateTangentMap (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (B := ℂ ⊗[ℝ] A₂) (productCoordinateSnd A₁ A₂))))
    rw [← coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₁)
        (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (C := ℂ ⊗[ℝ] A₂)
        (productCoordinateInl A₁ A₂) (productCoordinateSnd A₁ A₂),
      ← coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₂)
        (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (C := ℂ ⊗[ℝ] A₂)
        (productCoordinateInr A₁ A₂) (productCoordinateSnd A₁ A₂),
      productCoordinateSnd_inl A₁ A₂, productCoordinateSnd_inr A₁ A₂,
      coordinateTangentMap_id (A := ℂ ⊗[ℝ] A₂),
      coordinateTangentMap_unit_counit (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] A₂)]
    ext Y <;> simp
  ·
    change (product (A := ℂ ⊗[ℝ] A₂)
      (trivial : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₂) g) Q₂.adjoint).coact =
      ((productCoordinateSnd A₁ A₂).toCoalgHom.toLinearMap.lTensor (g × h)).comp
        (product (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (corestrict Q₁.adjoint (productCoordinateInl A₁ A₂))
          (corestrict Q₂.adjoint (productCoordinateInr A₁ A₂))).coact
    rw [← corestrict_coact (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (D := ℂ ⊗[ℝ] A₂)
        (V := g × h) (product (A := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (corestrict Q₁.adjoint (productCoordinateInl A₁ A₂))
          (corestrict Q₂.adjoint (productCoordinateInr A₁ A₂))) (productCoordinateSnd A₁ A₂),
      corestrict_product, corestrict_comp, corestrict_comp,
      productCoordinateSnd_inl, productCoordinateSnd_inr, corestrict_id, corestrict_unit_counit]

section RestrictFirst

variable {A₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  {Q₀ : GKCoordinates (ℂ ⊗[ℝ] A₀) g} (r : GKCoordinates.CompactRestriction Q₁ Q₀)

local notation "p₁" => productCoordinateInl A₁ A₂
local notation "p₂" => productCoordinateInr A₁ A₂
local notation "q₁" => productCoordinateInl A₀ A₂
local notation "q₂" => productCoordinateInr A₀ A₂
local notation "f" => productCoordinateLift A₁ A₂ (B := ℂ ⊗[ℝ] (A₀ ⊗[ℝ] A₂))
  (BialgHom.comp q₁ (GKCoordinates.CompactRestriction.coordinate r)) q₂
local notation "Cₚ" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Dₚ" => ℂ ⊗[ℝ] (A₀ ⊗[ℝ] A₂)
local notation "t₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := Cₚ) p₁
local notation "t₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := Cₚ) p₂
local notation "u₁" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₀) (B := Dₚ) q₁
local notation "u₂" => coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := Dₚ) q₂
local notation "t" => coordinateTangentMap (A := Cₚ) (B := Dₚ) f

include r in
set_option maxHeartbeats 1200000 in
/-- Restriction of the central compact group in a product of algebraic
pairs, leaving the second compact group and Lie algebra unchanged. -/
def productPairCoordinates_restrictFirst :
    GKCoordinates.CompactRestriction (productPairCoordinates Q₁ Q₂) (productPairCoordinates Q₀ Q₂) := by
  have h₁ : (f).comp (p₁) = (q₁).comp r.coordinate := productCoordinateLift_inl A₁ A₂ _ _
  have h₂ : (f).comp (p₂) = (q₂) := productCoordinateLift_inr A₁ A₂ _ _
  refine compactRestrictionOfCoordinate (C := Cₚ) (D := Dₚ) (productPairCoordinates Q₁ Q₂)
    (productPairCoordinates Q₀ Q₂) (f) ?_ ?_
  · have ht : coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] A₀) r.coordinate =
        r.tangent := by
      apply LieHom.ext
      intro D
      apply tangentFunctional_injective
      exact (coordinateTangentMap_functional r.coordinate D).trans (r.tangent_eq D)
    have h₁t : (t₁).comp (t) = r.tangent.comp (u₁) := by
      rw [← coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₁) (B := Cₚ) (C := Dₚ) p₁ f,
        h₁, coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₁) (B := ℂ ⊗[ℝ] A₀)
          (C := Dₚ) r.coordinate q₁, ht]
    have h₂t : (t₂).comp (t) = (u₂) := by
      rw [← coordinateTangentMap_comp (A := ℂ ⊗[ℝ] A₂) (B := Cₚ) (C := Dₚ) p₂ f, h₂]
    change (Q₀.inclusion.comp (u₁)).prod (Q₂.inclusion.comp (u₂)) =
      (Q₁.inclusion.comp ((t₁).comp (t))).prod (Q₂.inclusion.comp ((t₂).comp (t)))
    rw [h₁t, h₂t, r.inclusion_eq] <;> rfl
  · have h₀ : corestrict Q₁.adjoint r.coordinate = Q₀.adjoint :=
      TauCeti.Comodule.ext ((corestrict_coact _ _).trans r.adjoint_eq.symm)
    let source := product (A := Cₚ) (corestrict Q₁.adjoint p₁) (corestrict Q₂.adjoint p₂)
    let target := product (A := Dₚ) (corestrict Q₀.adjoint q₁) (corestrict Q₂.adjoint q₂)
    change target.coact = ((f).toCoalgHom.toLinearMap.lTensor (g × h)).comp source.coact
    rw [← corestrict_coact source (f)]
    rw [corestrict_product, corestrict_comp, corestrict_comp, h₁, h₂,
      ← corestrict_comp, h₀]

theorem productPairCoordinates_restrictFirst_coordinate :
    (productPairCoordinates_restrictFirst Q₁ Q₂ r).coordinate = (f) := rfl

end RestrictFirst

set_option maxHeartbeats 1000000 in
theorem productPairCoordinates_restrictFirst_identity_coordinate :
    (productPairCoordinates_restrictFirst Q₁ Q₂ (.identity Q₁)).coordinate =
      BialgHom.id ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) := by
  rw [productPairCoordinates_restrictFirst_coordinate]
  have hidentity : (GKCoordinates.CompactRestriction.identity Q₁).coordinate =
      BialgHom.id ℂ (ℂ ⊗[ℝ] A₁) := rfl
  rw [hidentity, BialgHom.comp_id, productCoordinateLift_self]

end ClassicalFPP
