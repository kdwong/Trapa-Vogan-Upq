import AlgebraicFPP.InductionStageCochains
import AlgebraicFPP.IsolatedCochain
import AlgebraicFPP.CompactTangentObject

/-! The multiplicity of a compact type supported in a single cochain degree. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalCoinduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  [FiniteDimensional ℂ g] {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (Q : InductionStage P B)
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "Res" => P.compactRestrictionFunctor
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections

theorem isolated_multiplicity (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (h : ∀ i, i ≠ n →
      letI := Q.exteriorCompact i
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom T.coaction
      letI := tensor ℂ B (Eᶜ i) T.V
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] T.V) X.V, z = 0)
    (hn : letI := Q.exteriorCompact n
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom T.coaction
      letI := tensor ℂ B (Eᶜ n) T.V
      letI := X.coaction
      ∃ z : Hom ℂ B ((Eᶜ n) ⊗[ℂ] T.V) X.V, z ≠ 0) :
    ∃ f : T ⟶ (Res).obj ((Q.derived n).obj X), f ≠ 0 := by
  have h₀ (i : ℕ) (hi : i ≠ n) (z : (Q.compactCoefficientComplex T X).X i) : z = 0 := by
    apply (Q.compactCochainEquiv T X i).injective
    exact (h i hi _).trans (map_zero _).symm
  letI := Q.exteriorCompact n
  letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom T.coaction
  letI := tensor ℂ B (Eᶜ n) T.V
  letI := X.coaction
  obtain ⟨z,hz⟩ := hn
  obtain ⟨w,rfl⟩ := (Q.compactCochainEquiv T X n).surjective z
  have hw : w ≠ 0 := fun e ↦ hz (by rw [e,map_zero])
  obtain ⟨x,hx⟩ := @LieCochain.class_of_isolated_cochain
    (Q.compactCoefficientComplex T X) n h₀ w hw
  obtain ⟨f,rfl⟩ := (Q.compactHomIso T X n).toLinearEquiv.surjective x
  exact ⟨f,fun e ↦ hx (by rw [e,map_zero])⟩

/-- The same criterion on the underlying rational compact type. -/
theorem isolated_occurrence (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (τ : CompactType A)
    (h : ∀ i, i ≠ n →
      letI := Q.exteriorCompact i
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom τ.action
      letI := tensor ℂ B (Eᶜ i) (Fin τ.dim → ℂ)
      letI := X.coaction
      ∀ z : Hom ℂ B ((Eᶜ i) ⊗[ℂ] (Fin τ.dim → ℂ)) X.V, z = 0)
    (hn : letI := Q.exteriorCompact n
      letI := corestrictRationalComodule Q.compact.coordinate.toCoalgHom τ.action
      letI := tensor ℂ B (Eᶜ n) (Fin τ.dim → ℂ)
      letI := X.coaction
      ∃ z : Hom ℂ B ((Eᶜ n) ⊗[ℂ] (Fin τ.dim → ℂ)) X.V, z ≠ 0) :
    τ.Occurs ((Q.derived n).obj X).coaction := by
  have hi : ∃ f : τ.tangentObject P ⟶ (Res).obj ((Q.derived n).obj X), f ≠ 0 := by
    apply Q.isolated_multiplicity X n (τ.tangentObject P)
    · rw [τ.tangentObject_coaction P]
      exact h
    rw [τ.tangentObject_coaction P]
    exact hn
  obtain ⟨f,hf⟩ := hi
  letI := τ.action
  letI := ((Q.derived n).obj X).coaction
  refine ⟨τ.tangentHom P _ f,?_⟩
  change linearMap f ≠ 0
  exact fun he ↦ hf (hom_ext he)

end InductionStage

end ClassicalFPP
