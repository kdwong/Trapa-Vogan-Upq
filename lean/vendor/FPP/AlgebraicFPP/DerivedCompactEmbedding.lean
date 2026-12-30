import AlgebraicFPP.RelativeCompactEmbedding
import ClassicalFPP.DerivedZuckermanFiniteMultiplicity

/-! The compact multiplicity bound before specialization to parabolic induction. -/
noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators

set_option maxHeartbeats 1060000
set_option maxRecDepth 3500
namespace ClassicalFPP
namespace GKCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  (G : GKCoordinates A g) (hA : AlgebraicPointsSeparate A)
  (hGc : ∀ (p : WithConv (A →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ A),
    atPoint p.ofConv G.adjoint (G.inclusion t) = G.inclusion (conjugateTangent p t))
variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  {Q : GKCoordinates B g} [FiniteDimensional ℂ g]
variable [G.Presentation] [R : Q.Presentation]

/-- For arbitrary algebraic pairs the multiplicity in the derived
Zuckerman functor is bounded by the corresponding exterior tensor
multiplicity on the smaller group. -/
theorem zuckerman_compact_embedding
    (r : CompactRestriction G Q) (hB : AlgebraicPointsSeparate B)
    (hG : EnvelopingCoaction.PreservesBracket G.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hGi : Function.Injective G.inclusion)
    (hGd : ∀ t x, LinearMap.tensorComponent (tangentFunctional A t) (G.adjoint.coact x) =
      ⁅G.inclusion t, x⁆)
    (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) =
      ⁅Q.inclusion t, x⁆)
    (hQc : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ B),
      atPoint p.ofConv Q.adjoint (Q.inclusion t) = Q.inclusion (conjugateTangent p t))
    (hAred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (V : Representations.{u} Q) (n : ℕ)
    (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (d : TauCeti.Comodule ℂ A U) :
    let E := ⋀[ℂ]^n (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule)
    let X := (zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V
    letI := d
    letI := X.coaction
    letI := compactTangentExteriorCoaction G hA hGc r hB hQc n
    letI := corestrictRationalComodule r.coordinate.toCoalgHom d
    letI := tensor ℂ B E U
    letI := V.coaction
    ∃ f : Hom ℂ A U X.V →ₗ[ℂ] Hom ℂ B (E ⊗[ℂ] U) V.V, Function.Injective f := by
  let k := tangentImage G
  let K := tangentImagePair G hA hGc
  let M := SectionFour.coordinateRestrictedPair K r.coordinate
  letI : M.Presentation := restrictedTangentPresentation G hA hGc r
  let s := SectionFour.coordinatePairRestriction K r.coordinate
  have hKi := tangentImagePair_inclusion G hA hGc
  have hKa := tangentImagePair_adjoint G hA hGc
  have hMi := tangentImagePair_restrict_inclusion G hA hGc r
  have hMa := tangentImagePair_restrict_adjoint G hA hGc r
  have hK := EnvelopingCoaction.preservesBracket_of_injective _ _ hG k.incl (Subtype.val_injective : Function.Injective k.incl) hKa
  have hM := EnvelopingCoaction.preservesBracket_of_injective _ _ hQ k.incl (Subtype.val_injective : Function.Injective k.incl) hMa
  have hMd := subpair_adjoint_differential k.incl (Subtype.val_injective : Function.Injective k.incl) hMi hMa hQd
  have hMc := subpair_inclusion_conjugateTangent k.incl (Subtype.val_injective : Function.Injective k.incl) hMi hMa hQc
  have hfull : Function.Bijective K.inclusion :=
    ⟨fun a b h ↦ hGi (congrArg Subtype.val h), G.inclusion.surjective_rangeRestrict⟩
  have hconj := subpair_inclusion_conjugateTangent k.incl
    (Subtype.val_injective : Function.Injective k.incl) hKi hKa hGc
  let T := K.fullTangentRationalModule hfull hA hconj d
  have hcT : T.coaction = d := K.fullTangentRationalModule_coaction hfull hA hconj d
  letI : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ U)
  let H := tangentImage M
  let J := tangentImagePair M hB hMc
  have hJi := tangentImagePair_inclusion M hB hMc
  have hJa := tangentImagePair_adjoint M hB hMc
  let Y := (restrictLieFunctor k.incl hMi hMa).obj V
  have hcY : Y.coaction = V.coaction := inflate_coaction k.incl hMi hMa V
  let X := (zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V
  let X₀ := (restrictLieFunctor k.incl hKi hKa).obj X
  have hcX : X₀.coaction = X.coaction := inflate_coaction k.incl hKi hKa X
  let e := (RationalInduction.zuckermanDerivedLieRestrictionIso k r s rfl hB
    hG hQ hKa hMa hKi hMi hGd hQd hK hM n).app V
  letI := d
  letI := X.coaction
  let e₀ : (T ⟶ X₀) ≃ₗ[ℂ] Hom ℂ A U X.V :=
    (fullCompactHomEquiv G.inclusion.surjective_rangeRestrict T X₀).trans
      (homAlongCoaction (U := U) (V := X.V) hcT hcX)
  let e₁ := ((linearCoyoneda ℂ _).obj (Opposite.op T)).mapIso e
  obtain ⟨q,hq⟩ := LieCochain.compact_cochain_embedding H J hM hJa hB hJi hMd
    M.inclusion.surjective_rangeRestrict s hK G.inclusion.surjective_rangeRestrict
    hAred hBred T Y n
  let W := LieCochain.relativeExteriorGKModule H M J hM hJa hB hJi hMd n
  let E := ⋀[ℂ]^n (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule)
  letI : TauCeti.Comodule ℂ B E := compactTangentExteriorCoaction G hA hGc r hB hQc n
  letI : TauCeti.Comodule ℂ B U := corestrictRationalComodule r.coordinate.toCoalgHom d
  letI : TauCeti.Comodule ℂ B V.V := V.coaction
  letI : AddCommGroup (E ⊗[ℂ] U) := inferInstance
  letI : Module ℂ (E ⊗[ℂ] U) := inferInstance
  letI : TauCeti.Comodule ℂ B (E ⊗[ℂ] U) := tensor ℂ B E U
  let B₀ := (restrictLieFunctor H.incl hJi hJa).obj ((restrictCompactFunctor s).obj T)
  have hcB : B₀.coaction = corestrictRationalComodule r.coordinate.toCoalgHom d := by
    refine (inflate_coaction H.incl hJi hJa (restrictCompact s T)).trans ?_
    exact (restrictCompact_coaction s T).trans
      (congrArg (fun c₀ : TauCeti.Comodule ℂ A U ↦
        corestrictRationalComodule r.coordinate.toCoalgHom c₀) hcT)
  have hcW : W.coaction = compactTangentExteriorCoaction G hA hGc r hB hQc n :=
    LieCochain.relativeExterior_coaction H M J hM hJa hB hJi hMd n
  have hcS : (Representations.tensorProduct W B₀ hB).coaction = tensor ℂ B E U := by
    refine (tensorProduct_coaction W B₀ hB).trans ?_
    rw [hcW, hcB] <;> rfl
  let S := Representations.tensorProduct W B₀ hB
  letI := S.coaction
  letI := Y.coaction
  let eQ : Hom ℂ B S.V Y.V ≃ₗ[ℂ] Hom ℂ B (E ⊗[ℂ] U) V.V :=
    homAlongCoaction (U := E ⊗[ℂ] U) (V := V.V) hcS hcY
  exact ⟨eQ.toLinearMap.comp (q.comp (e₁.toLinearEquiv.toLinearMap.comp e₀.symm.toLinearMap)),
    eQ.injective.comp (hq.comp (e₁.toLinearEquiv.injective.comp e₀.symm.injective))⟩

end GKCoordinates

end ClassicalFPP
