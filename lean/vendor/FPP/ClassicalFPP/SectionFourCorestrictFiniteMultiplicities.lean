import ClassicalFPP.InjectiveCorestriction
import SharedGK.Modules.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private theorem corestrict_inverse_cancel {S R W : Type*}
    [CommRing S] [HopfAlgebra ℂ S] [CommRing R] [HopfAlgebra ℂ R]
    [AddCommGroup W] [Module ℂ W] (f : S ≃ₐc[ℂ] R) (ρ : TauCeti.Comodule ℂ R W) :
    corestrictRationalComodule f.toBialgHom.toCoalgHom
      (corestrictRationalComodule f.symm.toBialgHom.toCoalgHom ρ) = ρ := by
  have h : f.toBialgHom.toCoalgHom.toLinearMap.comp f.symm.toBialgHom.toCoalgHom.toLinearMap =
    LinearMap.id := LinearMap.ext (fun x ↦ f.apply_symm_apply x)
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro x
  change TensorProduct.map LinearMap.id f.toBialgHom.toCoalgHom.toLinearMap
    (TensorProduct.map LinearMap.id f.symm.toBialgHom.toCoalgHom.toLinearMap (ρ.coact x)) = ρ.coact x
  rw [TensorProduct.map_map, LinearMap.id_comp, h, TensorProduct.map_id, LinearMap.id_apply]

/-- An isomorphism of coordinate algebras preserves finite compact multiplicities. -/
theorem corestrict_finiteMultiplicities_of_bialgEquiv {A B W : Type*}
    [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
    [AddCommGroup W] [Module ℂ W] (f : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] B))
    (ρ : RationalRepresentation A W) (hρ : HasFiniteMultiplicities ρ) :
    HasFiniteMultiplicities
      (corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] B) f.toBialgHom.toCoalgHom ρ) := by
  letI := ρ
  intro t σ hs
  let σ₀ := corestrictRationalComodule (C := ℂ ⊗[ℝ] B) (D := ℂ ⊗[ℝ] A)
    f.symm.toBialgHom.toCoalgHom σ
  have he : corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] B)
      f.toBialgHom.toCoalgHom σ₀ = σ :=
    corestrict_inverse_cancel f σ
  have hsimple :
      letI := σ₀
      Nontrivial (Fin t → ℂ) ∧
        ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A) (Fin t → ℂ), S = ⊥ ∨ S = ⊤ := by
    letI := σ
    letI := σ₀
    let E := corestrictSubcomoduleOrderIso (C := ℂ ⊗[ℝ] B) (D := ℂ ⊗[ℝ] A)
      f.symm.toBialgHom.toCoalgHom f.symm.injective σ
    refine ⟨hs.1, ?_⟩
    intro S
    rcases hs.2 (E.symm S) with h | h
    · exact Or.inl ((E.apply_symm_apply S).symm.trans ((congrArg E h).trans E.map_bot))
    · exact Or.inr ((E.apply_symm_apply S).symm.trans ((congrArg E h).trans E.map_top))
  letI := σ₀
  letI : Module.Finite ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin t → ℂ) W) := hρ t σ₀ hsimple
  rw [← he]
  exact Module.Finite.equiv
    (corestrictHomEquiv_of_injective (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] B)
      f.toBialgHom.toCoalgHom f.injective σ₀ ρ)

end ClassicalFPP.SectionFour
