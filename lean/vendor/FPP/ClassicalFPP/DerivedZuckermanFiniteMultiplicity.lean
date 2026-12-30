import ClassicalFPP.NonzeroAlongCoaction
import ClassicalFPP.HomAlongCoaction
import SharedGK.Modules.Subpairs
import ClassicalFPP.RelativeCompactFiniteMultiplicity
import ClassicalFPP.FullTangentRationalGKModule
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.LieSubpairCovariance
import ClassicalFPP.PairCoordinateTransport
import ClassicalFPP.ExteriorGradingSpectrum

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct BigOperators

namespace ClassicalFPP.GKCoordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A g : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  (G : GKCoordinates A g) (hA : AlgebraicPointsSeparate A)
  (hGc : ∀ (p : WithConv (A →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ A),
    atPoint p.ofConv G.adjoint (G.inclusion t) = G.inclusion (conjugateTangent p t))

abbrev tangentImage := G.inclusion.range

private def tangentImageSubcomodule :
    letI := G.adjoint; TauCeti.Subcomodule ℂ A g :=
  subcomoduleOfAlgebraicPoints hA G.adjoint (tangentImage G).toSubmodule (by
    rintro p _ ⟨t, rfl⟩
    exact ⟨conjugateTangent (toConv p) t, (hGc (toConv p) t).symm⟩)

def tangentImagePair : GKCoordinates A (tangentImage G) where
  inclusion := G.inclusion.rangeRestrict
  adjoint :=
    letI := G.adjoint
    (tangentImageSubcomodule G hA hGc).instComodule

theorem tangentImagePair_inclusion :
    (tangentImage G).incl.comp (tangentImagePair G hA hGc).inclusion = G.inclusion := rfl

theorem tangentImagePair_adjoint :
    ((tangentImage G).incl.toLinearMap.rTensor A).comp (tangentImagePair G hA hGc).adjoint.coact =
      G.adjoint.coact.comp (tangentImage G).incl.toLinearMap :=
  letI := G.adjoint
  (TauCeti.Subcomodule.subtype (tangentImageSubcomodule G hA hGc)).map_coact

instance tangentImagePresentation [R : G.Presentation] :
    (tangentImagePair G hA hGc).Presentation :=
  R.subalgebra _ (tangentImagePair_inclusion G hA hGc) (tangentImagePair_adjoint G hA hGc)

variable {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
  {Q : GKCoordinates B g} [FiniteDimensional ℂ g]

/-- The fine compact coordinate restriction retains the original tangent inclusion. -/
theorem tangentImagePair_restrict_inclusion (r : CompactRestriction G Q) :
    (tangentImage G).incl.comp (SectionFour.coordinateRestrictedPair
      (tangentImagePair G hA hGc) r.coordinate).inclusion = Q.inclusion := by
  ext t
  change (tangentImage G).incl ((tangentImagePair G hA hGc).inclusion
    (coordinateTangentMap r.coordinate t)) = Q.inclusion t
  have ht : coordinateTangentMap r.coordinate t = r.tangent t :=
    tangentFunctional_injective ((coordinateTangentMap_functional r.coordinate t).trans (r.tangent_eq t))
  rw [ht]
  exact (DFunLike.congr_fun r.inclusion_eq t).symm

/-- The fine compact coordinate restriction retains the original adjoint coaction. -/
theorem tangentImagePair_restrict_adjoint (r : CompactRestriction G Q) :
    ((tangentImage G).incl.toLinearMap.rTensor B).comp
        (SectionFour.coordinateRestrictedPair (tangentImagePair G hA hGc) r.coordinate).adjoint.coact =
      Q.adjoint.coact.comp (tangentImage G).incl.toLinearMap := by
  let k := tangentImage G
  let f := k.incl.toLinearMap
  let c := r.coordinate.toCoalgHom.toLinearMap
  let K := tangentImagePair G hA hGc
  have hi : (f.rTensor A).comp K.adjoint.coact = G.adjoint.coact.comp f :=
    tangentImagePair_adjoint G hA hGc
  rw [r.adjoint_eq]
  change (f.rTensor B).comp ((c.lTensor k).comp K.adjoint.coact) =
    ((c.lTensor g).comp G.adjoint.coact).comp f
  rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor,
    ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_assoc, hi, ← LinearMap.comp_assoc]

variable [G.Presentation] [R : Q.Presentation]

def restrictedTangentPresentation (r : CompactRestriction G Q) :
    (SectionFour.coordinateRestrictedPair (tangentImagePair G hA hGc) r.coordinate).Presentation :=
  R.subalgebra _ (tangentImagePair_restrict_inclusion G hA hGc r)
    (tangentImagePair_restrict_adjoint G hA hGc r)

include hA hGc in
/-- All finite compact multiplicities remain finite under derived compact change.
The calculation restricts to the image of the larger compact tangent Lie algebra
before applying relative Chevalley–Eilenberg cohomology. -/
theorem finite_zuckermanDerived_compactHom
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
    (V : Representations.{u} Q)
    (hV : ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (d : TauCeti.Comodule ℂ B W), letI := d; letI := V.coaction
        Module.Finite ℂ (Hom ℂ B W V.V))
    (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (d : TauCeti.Comodule ℂ A W) :
    let X := (zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V
    letI := d; letI := X.coaction; Module.Finite ℂ (Hom ℂ A W X.V) := by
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
  let H := tangentImage M
  let J := tangentImagePair M hB hMc
  let Y := (restrictLieFunctor k.incl hMi hMa).obj V
  have hcY : Y.coaction = V.coaction := inflate_coaction k.incl hMi hMa V
  letI : FiniteDimensional ℂ T.V := inferInstanceAs (FiniteDimensional ℂ W)
  let e := (RationalInduction.zuckermanDerivedLieRestrictionIso k r s rfl hB
    hG hQ hKa hMa hKi hMi hGd hQd hK hM n).app V
  let eT := ((linearCoyoneda ℂ _).obj (Opposite.op T)).mapIso e
  let Y₀ := (zuckermanDerived hK hM s.coordinate.toCoalgHom.toLinearMap n).obj Y
  letI : Module.Finite ℂ (T ⟶ Y₀) :=
    LieCochain.finite_zuckermanCompactHom_of_finiteCompactHom H J hM
      (tangentImagePair_adjoint M hB hMc) hB (tangentImagePair_inclusion M hB hMc) hMd
      M.inclusion.surjective_rangeRestrict s hK G.inclusion.surjective_rangeRestrict
      hAred hBred T Y (fun S _ _ _ c ↦ by
        letI := c
        letI := V.coaction
        letI : Module.Finite ℂ (Hom ℂ B S V.V) := hV S c
        exact Module.Finite.equiv
          (homAlongCoaction (U := S) (V := V.V) (rfl : c = c) hcY.symm)) n
  let X := (zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V
  let X₀ := (restrictLieFunctor k.incl hKi hKa).obj X
  have hcX : X₀.coaction = X.coaction := inflate_coaction k.incl hKi hKa X
  let eHom : (T ⟶ Y₀) ≃ₗ[ℂ] (T ⟶ X₀) := eT.symm.toLinearEquiv
  letI : Module.Finite ℂ (T ⟶ X₀) := Module.Finite.equiv eHom
  letI := d
  letI := X.coaction
  let e₀ : (T ⟶ X₀) ≃ₗ[ℂ] Hom ℂ A W X.V :=
    (fullCompactHomEquiv G.inclusion.surjective_rangeRestrict T X₀).trans
      (homAlongCoaction (U := W) (V := X.V) hcT hcX)
  exact Module.Finite.equiv e₀

/-- The fine tangent Lie algebra inside the outer compact tangent Lie algebra. -/
abbrev restrictedTangentImage (r : CompactRestriction G Q) :
    LieSubalgebra ℂ (tangentImage G) :=
  (SectionFour.coordinateRestrictedPair (tangentImagePair G hA hGc) r.coordinate).inclusion.range

/-- The action of a fine tangent vector on the relative compact Lie algebra quotient. -/
abbrev compactTangentQuotientGrading (r : CompactRestriction G Q)
    (t : AlgebraicGroupLieAlgebra ℂ B) :
    Module.End ℂ (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule) :=
  LieCochain.quotientAdjointLieHom (restrictedTangentImage G hA hGc r)
    ((SectionFour.coordinateRestrictedPair (tangentImagePair G hA hGc) r.coordinate).inclusion.rangeRestrict t)

/-- The rational exterior coefficient of the relative compact tangent quotient. -/
abbrev compactTangentExteriorCoaction
    (r : CompactRestriction G Q) (hB : AlgebraicPointsSeparate B)
    (hQc : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ B),
      atPoint p.ofConv Q.adjoint (Q.inclusion t) = Q.inclusion (conjugateTangent p t))
    (n : ℕ) : TauCeti.Comodule ℂ B
      (⋀[ℂ]^n (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule)) :=
  let k := tangentImage G
  let M := SectionFour.coordinateRestrictedPair (tangentImagePair G hA hGc) r.coordinate
  letI : M.Presentation := restrictedTangentPresentation G hA hGc r
  let hi := tangentImagePair_restrict_inclusion G hA hGc r
  let ha := tangentImagePair_restrict_adjoint G hA hGc r
  let hc := subpair_inclusion_conjugateTangent k.incl (Subtype.val_injective : Function.Injective k.incl) hi ha hQc
  let J := tangentImagePair M hB hc
  exteriorPowerComodule (LieCochain.quotientAdjointComodule (tangentImage M) M J
    (tangentImagePair_adjoint M hB hc) hB) n

/-- The infinitesimal action on the rational exterior coefficient is
the exterior derivation of the induced adjoint action. -/
theorem compactTangentExteriorCoaction_lieAction
    (r : CompactRestriction G Q) (hB : AlgebraicPointsSeparate B)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hQd : ∀ t x, LinearMap.tensorComponent (tangentFunctional B t) (Q.adjoint.coact x) =
      ⁅Q.inclusion t, x⁆)
    (hQc : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (t : AlgebraicGroupLieAlgebra ℂ B),
      atPoint p.ofConv Q.adjoint (Q.inclusion t) = Q.inclusion (conjugateTangent p t))
    (n : ℕ) (t : AlgebraicGroupLieAlgebra ℂ B) :
    let E := ⋀[ℂ]^n (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule)
    letI := compactTangentExteriorCoaction G hA hGc r hB hQc n
    RationalComodule.lieAction (B := B) E t =
      LieCochain.exteriorAction (compactTangentQuotientGrading G hA hGc r t) n := by
  let k := tangentImage G
  let M := SectionFour.coordinateRestrictedPair (tangentImagePair G hA hGc) r.coordinate
  letI : M.Presentation := restrictedTangentPresentation G hA hGc r
  have hi := tangentImagePair_restrict_inclusion G hA hGc r
  have ha := tangentImagePair_restrict_adjoint G hA hGc r
  have hc := subpair_inclusion_conjugateTangent k.incl (Subtype.val_injective : Function.Injective k.incl) hi ha hQc
  let J := tangentImagePair M hB hc
  have hM := EnvelopingCoaction.preservesBracket_of_injective _ _ hQ k.incl (Subtype.val_injective : Function.Injective k.incl) ha
  have hd := subpair_adjoint_differential k.incl (Subtype.val_injective : Function.Injective k.incl) hi ha hQd
  let W := LieCochain.relativeExteriorGKModule (tangentImage M) M J hM
    (tangentImagePair_adjoint M hB hc) hB (tangentImagePair_inclusion M hB hc) hd n
  have hcW : W.coaction = compactTangentExteriorCoaction G hA hGc r hB hQc n :=
    LieCochain.relativeExterior_coaction (tangentImage M) M J hM (tangentImagePair_adjoint M hB hc)
      hB (tangentImagePair_inclusion M hB hc) hd n
  have het := (W.differential t).symm
  rw [hcW] at het
  exact het

/-- An occurring compact type gives one joint eigenvector of the coefficient.
In every direction its weight is the sum of the compact weight and the
weights of the same degree-sized subset of the exterior basis. The
eigenvector is the image of a basis tensor under a rational coefficient map. -/
theorem exists_zuckermanDerived_compactJointEigenvector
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
    (d : TauCeti.Comodule ℂ A U)
    {I : Type*} (t : I → AlgebraicGroupLieAlgebra ℂ B)
    {ι κ : Type u} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℂ (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule))
    (w : I → ι → ℂ)
    (hw : ∀ a i, compactTangentQuotientGrading G hA hGc r (t a) (b i) = w a i • b i)
    (c : Module.Basis κ ℂ U) (z : I → κ → ℂ)
    (hz : letI := corestrictRationalComodule r.coordinate.toCoalgHom d
      ∀ a j, RationalComodule.lieAction (B := B) U (t a) (c j) = z a j • c j)
    (f : letI := d
      letI := ((zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V).coaction
      Hom ℂ A U ((zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V).V)
    (hf : letI := d
      letI := ((zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V).coaction
      f ≠ 0) :
    let E := ⋀[ℂ]^n (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule)
    letI := compactTangentExteriorCoaction G hA hGc r hB hQc n
    letI := corestrictRationalComodule r.coordinate.toCoalgHom d
    letI := tensor ℂ B E U
    letI := V.coaction
    ∃ (q : Hom ℂ B (E ⊗[ℂ] U) V.V) (S : Set.powersetCard ι n) (j : κ),
      let v := q (b.exteriorPower n S ⊗ₜ[ℂ] c j)
      v ≠ 0 ∧ ∀ a, V.action (Q.inclusion (t a)) v = ((∑ i ∈ S.val, w a i) + z a j) • v := by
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
  let a := e₁.hom (e₀.symm f)
  have ha : a ≠ 0 := fun h ↦ hf
    (e₀.symm.injective ((e₁.toLinearEquiv.injective (h.trans (map_zero _).symm)).trans
      e₀.symm.map_zero.symm))
  obtain ⟨q, hq⟩ := LieCochain.exists_zuckermanCompactTensorCoefficient H J hM hJa hB hJi hMd
    M.inclusion.surjective_rangeRestrict s hK G.inclusion.surjective_rangeRestrict
    hAred hBred T Y n a ha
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
  let eQ := homAlongCoaction (U := E ⊗[ℂ] U) (V := V.V) hcS hcY
  let q₀ : Hom ℂ B (E ⊗[ℂ] U) V.V := eQ q
  have hq₀ : q₀ ≠ 0 := by
    have hne := homAlongCoaction_ne_zero (U := E ⊗[ℂ] U) (V := V.V) hcS hcY q hq
    exact hne
  let w₀ (a : I) (S : Set.powersetCard ι n) : ℂ := ∑ i ∈ S.val, w a i
  have he (a : I) (S : Set.powersetCard ι n) :
      RationalComodule.lieAction (B := B) E (t a) (b.exteriorPower n S) =
        w₀ a S • b.exteriorPower n S := by
    exact (LinearMap.congr_fun
      (compactTangentExteriorCoaction_lieAction G hA hGc r hB hQ hQd hQc n (t a))
      (b.exteriorPower n S)).trans
      (LieCochain.exteriorAction_eigenbasis _ b (w a) (hw a) n S)
  obtain ⟨S, j, hv, heq⟩ := RationalComodule.exists_nonzero_jointEigen_tensor_image
    (b.exteriorPower n) c t w₀ z he hz q₀ hq₀
  let v := q₀ (b.exteriorPower n S ⊗ₜ[ℂ] c j)
  refine ⟨q₀, S, j, hv, fun a ↦ ?_⟩
  exact (LinearMap.congr_fun (V.differential (t a)) v).trans (heq a)

/-- A compact type occurring in cohomology determines a coefficient
eigenvalue at a single tangent direction. -/
theorem exists_zuckermanDerived_compactEigenvector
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
    (d : TauCeti.Comodule ℂ A U)
    (t : AlgebraicGroupLieAlgebra ℂ B)
    {ι κ : Type u} [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι ℂ (tangentImage G ⧸ (restrictedTangentImage G hA hGc r).toSubmodule))
    (w : ι → ℂ) (hw : ∀ i, compactTangentQuotientGrading G hA hGc r t (b i) = w i • b i)
    (c : Module.Basis κ ℂ U) (z : κ → ℂ)
    (hz : letI := corestrictRationalComodule r.coordinate.toCoalgHom d
      ∀ j, RationalComodule.lieAction (B := B) U t (c j) = z j • c j)
    (f : letI := d
      letI := ((zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V).coaction
      Hom ℂ A U ((zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V).V)
    (hf : letI := d
      letI := ((zuckermanDerived hG hQ r.coordinate.toCoalgHom.toLinearMap n).obj V).coaction
      f ≠ 0) :
    ∃ (S : Set.powersetCard ι n) (j : κ) (v : V.V), v ≠ 0 ∧
      V.action (Q.inclusion t) v = ((∑ i ∈ S.val, w i) + z j) • v := by
  obtain ⟨q, S, j, hv, he⟩ := G.exists_zuckermanDerived_compactJointEigenvector hA hGc
    r hB hG hQ hGi hGd hQd hQc hAred hBred V n U d (fun _ : Unit ↦ t)
    b (fun _ ↦ w) (fun _ ↦ hw) c (fun _ ↦ z) (fun _ ↦ hz) f hf
  exact ⟨S, j, _, hv, he ()⟩

end ClassicalFPP.GKCoordinates
