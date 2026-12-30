import ClassicalFPP.ProductNoncompactCarrier
import ClassicalFPP.ProductCompactShiftedNorm

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP

@[instance_reducible] private def pushCoaction {C D V : Type*}
    [CommRing C] [HopfAlgebra ℂ C] [CommRing D] [HopfAlgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V) (f : C →ₐc[ℂ] D) :
    TauCeti.Comodule ℂ D V :=
  letI := d
  Corestrict (M := V) f.toCoalgHom

private theorem exists_corestricted_product_map {C₁ C₂ C V₁ V₂ : Type*}
    [CommRing C₁] [HopfAlgebra ℂ C₁] [CommRing C₂] [HopfAlgebra ℂ C₂]
    [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (d₁ : TauCeti.Comodule ℂ C₁ V₁) (d₂ : TauCeti.Comodule ℂ C₂ V₂)
    (S₁ : letI := d₁; TauCeti.Subcomodule ℂ C₁ V₁)
    (S₂ : letI := d₂; TauCeti.Subcomodule ℂ C₂ V₂)
    (f₁ : C₁ →ₐc[ℂ] C) (f₂ : C₂ →ₐc[ℂ] C) :
    ∃ c : TauCeti.Comodule ℂ C (S₁ × S₂),
      letI := c
      letI := product (pushCoaction (D := C) d₁ f₁) (pushCoaction (D := C) d₂ f₂)
      ∃ F : Hom ℂ C (S₁ × S₂) (V₁ × V₂),
        F.toLinearMap = S₁.toSubmodule.subtype.prodMap S₂.toSubmodule.subtype := by
  let _ := d₁
  let _ := d₂
  let _ := S₁.instComodule
  let _ := S₂.instComodule
  let c₁ := pushCoaction (D := C) S₁.instComodule f₁
  let c₂ := pushCoaction (D := C) S₂.instComodule f₂
  let e₁ := pushCoaction (D := C) d₁ f₁
  let e₂ := pushCoaction (D := C) d₂ f₂
  let _ := c₁
  let _ := c₂
  let _ := e₁
  let _ := e₂
  let _ := product c₁ c₂
  let _ := product e₁ e₂
  let i₁ := corestrictHom f₁.toCoalgHom (TauCeti.Subcomodule.subtype S₁)
  let i₂ := corestrictHom f₂.toCoalgHom (TauCeti.Subcomodule.subtype S₂)
  refine ⟨product c₁ c₂, productLift e₁ e₂
    (i₁.comp (productFst c₁ c₂)) (i₂.comp (productSnd c₁ c₂)), rfl⟩

private def transportInvHom {C V W : Type*} [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ C V) (E : W ≃ₗ[ℂ] V) :
    letI := d; letI := transport d E
    Hom ℂ C V W := by
  let _ := d
  let _ := transport d E
  refine ⟨E.symm.toLinearMap, ?_⟩
  apply LinearMap.ext
  intro v
  change (E.rTensor C).symm (d.coact v) =
    (E.rTensor C).symm (d.coact (E (E.symm v)))
  rw [E.apply_symm_apply]

private theorem inverse_product_range {V₁ V₂ W : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup W] [Module ℂ W] (E : W ≃ₗ[ℂ] V₁ × V₂)
    (S₁ : Submodule ℂ V₁) (S₂ : Submodule ℂ V₂)
    (F : (S₁ × S₂) →ₗ[ℂ] V₁ × V₂)
    (hF : F = S₁.subtype.prodMap S₂.subtype) :
    (E.symm.toLinearMap.comp F).range = (S₁.prod S₂).comap E.toLinearMap := by
  subst F
  ext w
  change (∃ x : S₁ × S₂, E.symm (x.1.val, x.2.val) = w) ↔
    (E w).1 ∈ S₁ ∧ (E w).2 ∈ S₂
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [E.apply_symm_apply] using And.intro x.1.property x.2.property
  · intro hw
    exact ⟨(⟨(E w).1, hw.1⟩, ⟨(E w).2, hw.2⟩), E.symm_apply_apply w⟩

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

include D₁ D₂

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_noncompact_subcomodule :
    letI := (productCartanPair P Q).adjoint
    ∃ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (ℂ ⊗[ℝ] (g × h)),
      S.toSubmodule = (productCartanPair P Q).p := by
  let _ := P.adjoint
  let _ := Q.adjoint
  let R := productPairCoordinates P.pairCoordinates Q.pairCoordinates
  let E := productComplexificationLieEquiv g h
  have hf := exists_corestricted_product_map
    (C₁ := ℂ ⊗[ℝ] A₁) (C₂ := ℂ ⊗[ℝ] A₂) (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (V₁ := ℂ ⊗[ℝ] g) (V₂ := ℂ ⊗[ℝ] h) P.adjoint Q.adjoint
  have hf := hf D₁.noncompact D₂.noncompact
  have hf := hf (productCoordinateInl A₁ A₂) (productCoordinateInr A₁ A₂)
  obtain ⟨c, F, hF⟩ := hf
  let _ := c
  let _ := R.adjoint
  let _ := (productCartanPair P Q).adjoint
  let I := transportInvHom (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    (V := (ℂ ⊗[ℝ] g) × (ℂ ⊗[ℝ] h)) (W := ℂ ⊗[ℝ] (g × h))
    R.adjoint E.toLinearEquiv
  let f := I.comp F
  refine ⟨f.range, ?_⟩
  have hr := inverse_product_range E.toLinearEquiv
    D₁.noncompact.toSubmodule D₂.noncompact.toSubmodule F.toLinearMap hF
  conv at hr =>
    rhs
    rw [D₁.noncompact_carrier, D₂.noncompact_carrier]
  have hr := hr.trans (productNoncompactCarrier P Q).symm
  exact (Hom.range_toSubmodule f).trans hr

/-- The rational noncompact subrepresentation of the original product adjoint action. -/
def productNoncompactSubcomodule :
    letI := (productCartanPair P Q).adjoint
    TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (ℂ ⊗[ℝ] (g × h)) :=
  (exists_noncompact_subcomodule D₁ D₂).choose

theorem productNoncompactSubcomodule_carrier :
    letI := (productCartanPair P Q).adjoint
    (productNoncompactSubcomodule D₁ D₂).toSubmodule = (productCartanPair P Q).p :=
  (exists_noncompact_subcomodule D₁ D₂).choose_spec

end ClassicalFPP
