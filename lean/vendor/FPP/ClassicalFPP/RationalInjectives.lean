import ClassicalFPP.PairKernels
import SharedGK.Resolutions.Injectives

noncomputable section
open CategoryTheory Langlands.HarishChandra
namespace ClassicalFPP.Representations

universe a g v

variable {A : Type a} {𝔤 : Type g} [CommRing A] [Bialgebra ℂ A]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {P : GKCoordinates A 𝔤} [R : P.Presentation]

/-- The cofree object of the shared algebraic category is injective.
Evaluation at the empty word is a left inverse of the coefficient map. -/
theorem exists_injective_embedding (X : Representations.{max a g v} P) :
    ∃ (I : Representations.{max a g v} P) (i : X.V →ₗ[ℂ] I.V),
      I.IsInjective ∧ X.Intertwines I i ∧ Function.Injective i := by
  let I : Representations.{max a g v} P := GK.cofree R.pair X.V
  let i : X ⟶ I := GK.cofreeLift (X := X) LinearMap.id
  have hi : Mono i := GK.cofreeLift_mono.{max a g v,g} X
  have hI : Injective I := GK.cofree_injective.{max a g v,g} (H := R.pair) (W := X.V)
  refine ⟨I, linearMap i, ?_, morphism_intertwines i, injective_of_mono i⟩
  intro Y Z j f hj hm hf
  let a := ofMap j hj
  let b := ofMap f hf
  have : Mono a := mono_of_injective a hm
  obtain ⟨k, hk⟩ := hI.factors b a
  exact ⟨linearMap k, morphism_intertwines k, congrArg linearMap hk⟩

end ClassicalFPP.Representations
