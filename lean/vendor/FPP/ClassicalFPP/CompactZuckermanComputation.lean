import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.RationalTangent
import ClassicalFPP.ZuckermanDerived
import ClassicalFPP.ResolutionExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

noncomputable section

open CategoryTheory TauCeti.Comodule

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]

/-- When the differentiated compact algebra is the entire Lie algebra, an intertwiner
for the rational compact actions also intertwines the Lie algebra actions. -/
theorem intertwines_of_full_compact (h : Function.Surjective P.inclusion)
    {X Y : Representations.{u} P} (f : X.V →ₗ[ℂ] Y.V)
    (hf : f.rTensor A ∘ₗ X.coact = Y.coact ∘ₗ f) : X.Intertwines Y f := by
  refine ⟨fun x v ↦ ?_, hf.symm⟩
  obtain ⟨D, rfl⟩ := h x
  let _ := X.coaction
  let _ := Y.coaction
  have e := (RationalComodule.differential_natural D (⟨f, hf⟩ : Hom ℂ A X.V Y.V) v).symm
  exact (congrArg f (LinearMap.congr_fun (X.differential D) v)).trans
    (e.trans (LinearMap.congr_fun (Y.differential D) (f v)).symm)

/-- The morphisms for a compact pair are the intertwiners for the rational compact actions. -/
def fullCompactHomEquiv (h : Function.Surjective P.inclusion) (X Y : Representations.{u} P) :
    letI := X.coaction
    letI := Y.coaction
    (X ⟶ Y) ≃ₗ[ℂ] Hom ℂ A X.V Y.V := by
  letI := X.coaction
  letI := Y.coaction
  exact
    { toFun := fun f ↦ ⟨linearMap f, (morphism_intertwines f).2.symm⟩
      invFun := fun f ↦ ofMap f.toLinearMap (intertwines_of_full_compact h _ f.map_coact)
      left_inv := fun _ ↦ hom_ext rfl
      right_inv := fun _ ↦ Hom.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }

/-- A finite-dimensional module for a linearly reductive compact pair is projective. -/
theorem projective_of_full_compact (h : Function.Surjective P.inclusion)
    (hred : RationalComodule.IsLinearlyReductive.{u} A) (X : Representations.{u} P)
    [FiniteDimensional ℂ X.V] : Projective X := by
  constructor
  intro Y Z f p _
  let _ := X.coaction
  let _ := Y.coaction
  let _ := Z.coaction
  let fp := fullCompactHomEquiv h Y Z p
  let ff := fullCompactHomEquiv h X Z f
  obtain ⟨s, hs⟩ := RationalComodule.postcompose_surjective hred fp (surjective_of_epi p) ff
  refine ⟨(fullCompactHomEquiv h X Y).symm s, hom_ext ?_⟩
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun hs x

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) (c : GKCoordinates.CompactRestriction P Q)

local notation "Res" => restrictCompactFunctor c
local notation "RΓ" => zuckermanDerived hP hQ c.coordinate.toCoalgHom.toLinearMap

/-- The multiplicity space associated with a finite-dimensional compact type in a derived
Zuckerman module is Ext from the restricted type. -/
def zuckermanCompactHomIsoExt [HasExt.{u} (Representations.{u} Q)]
    (h : Function.Surjective P.inclusion) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (V : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution V) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ (RΓ n).obj V) ≅
      ModuleCat.of ℂ (Abelian.Ext ((Res).obj T) V n) := by
  letI := projective_of_full_compact h hred T
  exact zuckermanDerivedHomIso hP hQ c T V I n ≪≫ injectiveHomologyIsoExt I ((Res).obj T) n

/-- The same multiplicity can be computed using the equivariant Hom complex of any
projective resolution of the restricted compact type. -/
def zuckermanCompactHomIsoProjective
    (h : Function.Surjective P.inclusion) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (V : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution V) (J : ProjectiveResolution ((Res).obj T)) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ (RΓ n).obj V) ≅
      (J.complex.linearYonedaObj ℂ V).homology n := by
  letI := enoughInjectives hQ
  letI : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  exact zuckermanCompactHomIsoExt hP hQ c h hred T V I n ≪≫ (projectiveHomologyIsoExt J V n).symm


set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact multiplicity calculation by a projective resolution commutes with
precomposition through a lift of the restricted morphism. -/
theorem zuckermanCompactHomIsoProjective_precomp
    (h : Function.Surjective P.inclusion) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    {T T' : Representations.{u} P} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V] (f : T ⟶ T')
    (V : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution V)
    (J : ProjectiveResolution ((Res).obj T)) (J' : ProjectiveResolution ((Res).obj T'))
    (ψ : ProjectiveResolution.Hom J J' ((Res).map f)) (n : ℕ) :
    ((linearCoyoneda ℂ _).map f.op).app ((RΓ n).obj V) ≫
      (zuckermanCompactHomIsoProjective hP hQ c h hred T V I J n).hom =
    (zuckermanCompactHomIsoProjective hP hQ c h hred T' V I J' n).hom ≫
      HomologicalComplex.homologyMap (linearYonedaObjPrecomp (R := ℂ) ψ.hom V) n := by
  let _ := enoughInjectives hQ
  let _ : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  let _ := projective_of_full_compact h hred T
  let _ := projective_of_full_compact h hred T'
  let a := (Res).map f
  let p := ((linearCoyoneda ℂ _).map f.op).app ((RΓ n).obj V)
  let β := HomologicalComplex.homologyMap (injectiveExtCochainPrecomp (R := ℂ) I a) n
  let γ := HomologicalComplex.homologyMap (linearYonedaObjPrecomp (R := ℂ) ψ.hom V) n
  let ε := extPrecomposition (R := ℂ) a V n
  let A₀ := zuckermanDerivedHomIso hP hQ c T V I n
  let A₁ := zuckermanDerivedHomIso hP hQ c T' V I n
  let B₀ := injectiveHomologyIsoExt (R := ℂ) I ((Res).obj T) n
  let B₁ := injectiveHomologyIsoExt (R := ℂ) I ((Res).obj T') n
  let C₀ := projectiveHomologyIsoExt (R := ℂ) J V n
  let C₁ := projectiveHomologyIsoExt (R := ℂ) J' V n
  have hA : p ≫ A₀.hom = A₁.hom ≫ β := zuckermanDerivedHomIso_precomp hP hQ c f V I n
  have hB : β ≫ B₀.hom = B₁.hom ≫ ε := injectiveHomologyIsoExt_precomp I a n
  have hC : γ ≫ C₀.hom = C₁.hom ≫ ε := projectiveHomologyIsoExt_precomp J J' a ψ V n
  have hCinv : ε ≫ C₀.inv = C₁.inv ≫ γ := by
    apply (cancel_epi C₁.hom).mp
    rw [← Category.assoc, ← hC, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  change p ≫ ((A₀.hom ≫ B₀.hom) ≫ C₀.inv) =
    ((A₁.hom ≫ B₁.hom) ≫ C₁.inv) ≫ γ
  simp only [Category.assoc, reassoc_of% hA, reassoc_of% hB, hCinv]

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projective-resolution computation of a derived Zuckerman multiplicity
is natural in the inducing coefficient. -/
theorem zuckermanCompactHomIsoProjective_naturality
    (h : Function.Surjective P.inclusion) (hred : RationalComodule.IsLinearlyReductive.{u} A)
    (T : Representations.{u} P) [FiniteDimensional ℂ T.V] {V V' : Representations.{u} Q} (f : V ⟶ V')
    (I : CategoryTheory.InjectiveResolution V) (I' : CategoryTheory.InjectiveResolution V')
    (ψ : InjectiveResolution.Hom I I' f) (J : ProjectiveResolution ((Res).obj T)) (n : ℕ) :
    ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((RΓ n).map f) ≫
      (zuckermanCompactHomIsoProjective hP hQ c h hred T V' I' J n).hom =
    (zuckermanCompactHomIsoProjective hP hQ c h hred T V I J n).hom ≫
      HomologicalComplex.homologyMap (linearYonedaObjPostcomp (R := ℂ) J.complex f) n := by
  let _ := enoughInjectives hQ
  let _ : HasExt.{u} (Representations.{u} Q) :=
    @hasExt_of_enoughInjectives (Representations.{u} Q) _ _
      (inferInstanceAs (LocallySmall.{u} (Representations.{u} Q))) _
  let _ := projective_of_full_compact h hred T
  let p := ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((RΓ n).map f)
  let β := HomologicalComplex.homologyMap
    (injectiveExtCochainPostcomp (R := ℂ) I I' f ψ ((Res).obj T)) n
  let γ := HomologicalComplex.homologyMap (linearYonedaObjPostcomp (R := ℂ) J.complex f) n
  let ε := extPostcomposition (R := ℂ) f ((Res).obj T) n
  let A₀ := zuckermanDerivedHomIso hP hQ c T V I n
  let A₁ := zuckermanDerivedHomIso hP hQ c T V' I' n
  let B₀ := injectiveHomologyIsoExt (R := ℂ) I ((Res).obj T) n
  let B₁ := injectiveHomologyIsoExt (R := ℂ) I' ((Res).obj T) n
  let C₀ := projectiveHomologyIsoExt (R := ℂ) J V n
  let C₁ := projectiveHomologyIsoExt (R := ℂ) J V' n
  have hA : p ≫ A₁.hom = A₀.hom ≫ β :=
    zuckermanDerivedHomIso_naturality hP hQ c T f I I' ψ n
  have hB : β ≫ B₁.hom = B₀.hom ≫ ε :=
    injectiveHomologyIsoExt_postcomp I I' f ψ ((Res).obj T) n
  have hC : γ ≫ C₁.hom = C₀.hom ≫ ε := projectiveHomologyIsoExt_postcomp J f n
  have hCinv : ε ≫ C₁.inv = C₀.inv ≫ γ := by
    apply (cancel_epi C₀.hom).mp
    rw [← Category.assoc, ← hC, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  change p ≫ ((A₁.hom ≫ B₁.hom) ≫ C₁.inv) =
    ((A₀.hom ≫ B₀.hom) ≫ C₀.inv) ≫ γ
  simpa only [Category.assoc] using
    ((CommSq.mk hA).vert_comp ((CommSq.mk hB).vert_comp (CommSq.mk hCinv))).w


end ClassicalFPP.Representations
