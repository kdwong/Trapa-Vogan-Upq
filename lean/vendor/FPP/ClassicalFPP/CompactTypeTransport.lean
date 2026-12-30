import ClassicalFPP.ExternalBottomLayer
import ClassicalFPP.InjectiveCorestriction

/-! Compact types under an isomorphism of joint actions or of coordinate rings. -/

noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP

/-- Corestriction along an isomorphism followed by its inverse recovers
the original coaction on the same vector space. -/
theorem corestrictRationalComodule_equiv_cancel
    {B C V : Type*} [CommRing B] [HopfAlgebra ℂ B] [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] (φ : B ≃ₐc[ℂ] C) (d : TauCeti.Comodule ℂ B V) :
    corestrictRationalComodule φ.symm.toBialgHom.toCoalgHom
      (corestrictRationalComodule φ.toBialgHom.toCoalgHom d) = d := by
  apply TauCeti.Comodule.ext
  ext v
  change TensorProduct.map LinearMap.id φ.symm.toBialgHom.toCoalgHom.toLinearMap
    (TensorProduct.map LinearMap.id φ.toBialgHom.toCoalgHom.toLinearMap (d.coact v)) = d.coact v
  rw [TensorProduct.map_map]
  have he : φ.symm.toBialgHom.toCoalgHom.toLinearMap.comp
      φ.toBialgHom.toCoalgHom.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro a
    exact φ.symm_apply_apply a
  rw [he, LinearMap.id_comp, TensorProduct.map_id, LinearMap.id_apply]

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]

/-- Isomorphisms of joint modules preserve occurrence of
every specified rational compact Levi type. -/
theorem leviType_occurs_pairIso_iff {X Y : Representations.{u} P}
    (e : X ≅ Y) (τ : LeviCompactType B) :
    τ.Occurs X.coaction ↔ τ.Occurs Y.coaction := by
  have forward {X Y : Representations.{u} P} (e : X ≅ Y)
      (hτ : τ.Occurs X.coaction) : τ.Occurs Y.coaction := by
    letI := τ.action
    letI := X.coaction
    letI := Y.coaction
    obtain ⟨f, hf⟩ := hτ
    let j : TauCeti.Comodule.Hom ℂ B X.V Y.V :=
      ⟨Representations.linearMap e.hom, (Representations.morphism_intertwines e.hom).2.symm⟩
    refine ⟨j.comp f, ?_⟩
    intro hz
    apply hf
    apply LinearMap.ext
    intro v
    apply (Representations.forgetLinear.mapIso e).toLinearEquiv.injective
    change Representations.linearMap e.hom (f.toLinearMap v) = _
    exact (LinearMap.congr_fun hz v).trans (map_zero _).symm
  exact ⟨forward e, forward e.symm⟩

end ClassicalFPP
