import ClassicalFPP.RightDerivedProjection
import ClassicalFPP.HomologyComparisonNaturality
import ClassicalFPP.RationalResolution
import ClassicalFPP.CompactRestrictionFunctor
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import ClassicalFPP.NormalizedInductionUnique
import Mathlib.CategoryTheory.Abelian.RightDerived

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]

/-- Injective presentations in the common abelian category. -/
theorem enoughInjectives (_hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) :
    EnoughInjectives (Representations.{u} Q) :=
  Langlands.HarishChandra.GK.enoughInjectives.{u,u} (inferInstance : Q.Presentation).pair

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint) (r : A →ₗ[ℂ] B)

/-- The right derived Zuckerman functors on algebraic joint modules. -/
def zuckermanDerived (n : ℕ) : Representations.{u} Q ⥤ Representations.{u} P :=
  let _ := enoughInjectives hQ
  (zuckermanFunctor.{u, u} (Q := Q) hP r).rightDerived n

/-- Any algebraic realization of right-derived Zuckerman induction computes the categorical functor. -/
theorem isDerivedZuckerman_nonempty_iso {n : ℕ} {M : Representations.{u} Q} {X : Representations.{u} P}
    (hX : IsDerivedZuckerman r n M X) :
    Nonempty (X ≅ (zuckermanDerived hP hQ r n).obj M) := by
  let _ := enoughInjectives hQ
  obtain ⟨I, J, e, h, he, hx⟩ := hX
  let F := zuckermanFunctor.{u, u} (Q := Q) hP r
  obtain ⟨E⟩ := J.nonempty_iso_of_isCohomology hx
  exact ⟨E ≪≫ (HomologicalComplex.homologyFunctor (Representations.{u} P) (.up ℕ) n).mapIso
    (Cochain.isoMapZuckerman.{u, u} hP r e h he) ≪≫ (I.toCategorical.isoRightDerivedObj F n).symm⟩

section Multiplicities

open Limits

private theorem preservesHomology_linearCoyoneda (X : Representations.{u} P) [hX : Projective X] :
    ((linearCoyoneda ℂ _).obj (Opposite.op X)).PreservesHomology := by
  let F := (linearCoyoneda ℂ _).obj (Opposite.op X)
  let U := forget (ModuleCat.{u} ℂ)
  have : (F ⋙ U).PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_coyoneda_obj X).mp hX
  have : F.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_preserves_of_reflects F U
  have : PreservesLimitsOfShape WalkingParallelPair (F ⋙ U) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingParallelPair (coyoneda.obj (Opposite.op X)))
  have : PreservesLimitsOfShape WalkingParallelPair F := preservesLimitsOfShape_of_reflects_of_preserves F U
  exact F.preservesHomology_of_preservesEpis_and_kernels

/-- Linear Hom out of a projective joint module is exact. -/
theorem projective_linearCoyoneda_preservesHomology (X : Representations.{u} P) [Projective X] :
    ((linearCoyoneda ℂ _).obj (Opposite.op X)).PreservesHomology :=
  preservesHomology_linearCoyoneda X

/-- Evaluation at a projective target object commutes with the right derived Zuckerman functors.
The resulting cohomology is computed by the equivariant maps from the restricted object
to an injective resolution. -/
def zuckermanDerivedHomIso (c : GKCoordinates.CompactRestriction P Q)
    (X : Representations.{u} P) [Projective X] (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    ModuleCat.of ℂ (X ⟶ (zuckermanDerived hP hQ c.coordinate.toCoalgHom.toLinearMap n).obj Y) ≅
      ((((linearCoyoneda ℂ _).obj (Opposite.op ((restrictCompactFunctor c).obj X))).mapHomologicalComplex
        (.up ℕ)).obj I.cocomplex).homology n := by
  letI := enoughInjectives hQ
  let Γ := zuckermanFunctor.{u, u} (Q := Q) hP c.coordinate.toCoalgHom.toLinearMap
  let F := (linearCoyoneda ℂ _).obj (Opposite.op X)
  letI : F.PreservesHomology := preservesHomology_linearCoyoneda X
  exact homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ n) (zuckermanHomIso c hP X)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The computation of derived Zuckerman multiplicities by an injective resolution
commutes with precomposition in the projective compact source. -/
theorem zuckermanDerivedHomIso_precomp (c : GKCoordinates.CompactRestriction P Q)
    {X X' : Representations.{u} P} [Projective X] [Projective X'] (f : X ⟶ X')
    (Y : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    ((linearCoyoneda ℂ _).map f.op).app
        ((zuckermanDerived hP hQ c.coordinate.toCoalgHom.toLinearMap n).obj Y) ≫
      (zuckermanDerivedHomIso hP hQ c X Y I n).hom =
    (zuckermanDerivedHomIso hP hQ c X' Y I n).hom ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex
          ((linearCoyoneda ℂ _).map ((restrictCompactFunctor c).map f).op)
          (ComplexShape.up ℕ)).app I.cocomplex) n := by
  let _ := enoughInjectives hQ
  let Γ := zuckermanFunctor.{u, u} (Q := Q) hP c.coordinate.toCoalgHom.toLinearMap
  let F := (linearCoyoneda ℂ _).obj (Opposite.op X)
  let F' := (linearCoyoneda ℂ _).obj (Opposite.op X')
  let _ : F.PreservesHomology := preservesHomology_linearCoyoneda X
  let _ : F'.PreservesHomology := preservesHomology_linearCoyoneda X'
  let u : F' ⟶ F := (linearCoyoneda ℂ _).map f.op
  let v := (linearCoyoneda ℂ _).map ((restrictCompactFunctor c).map f).op
  refine homologyComparisonIso_naturality I.cocomplex n (I.isoRightDerivedObj Γ n)
    (zuckermanHomIso c hP X) (zuckermanHomIso c hP X') u v ?_
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact zuckermanHomIso_precomp c hP f V a

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Derived Zuckerman multiplicities commute with a morphism of coefficients
and any lift to injective resolutions. -/
theorem zuckermanDerivedHomIso_naturality (c : GKCoordinates.CompactRestriction P Q)
    (X : Representations.{u} P) [Projective X] {Y Y' : Representations.{u} Q} (f : Y ⟶ Y')
    (I : CategoryTheory.InjectiveResolution Y) (I' : CategoryTheory.InjectiveResolution Y')
    (ψ : InjectiveResolution.Hom I I' f) (n : ℕ) :
    ((linearCoyoneda ℂ _).obj (Opposite.op X)).map
        ((zuckermanDerived hP hQ c.coordinate.toCoalgHom.toLinearMap n).map f) ≫
      (zuckermanDerivedHomIso hP hQ c X Y' I' n).hom =
    (zuckermanDerivedHomIso hP hQ c X Y I n).hom ≫
      HomologicalComplex.homologyMap
        ((((linearCoyoneda ℂ _).obj (Opposite.op ((restrictCompactFunctor c).obj X))).mapHomologicalComplex
          (ComplexShape.up ℕ)).map ψ.hom) n := by
  let _ := enoughInjectives hQ
  let Γ := zuckermanFunctor.{u, u} (Q := Q) hP c.coordinate.toCoalgHom.toLinearMap
  let F := (linearCoyoneda ℂ _).obj (Opposite.op X)
  let _ : F.PreservesHomology := preservesHomology_linearCoyoneda X
  have hψ : I.ι.f 0 ≫ ψ.hom.f 0 = f ≫ I'.ι.f 0 :=
    ψ.ι_f_zero_comp_hom_f_zero.trans
      (congrArg (fun a : Y ⟶ Y' ↦ a ≫ I'.ι.f 0) (CochainComplex.single₀_map_f_zero f))
  exact homologyComparisonIso_map ψ.hom n
    ((zuckermanDerived hP hQ c.coordinate.toCoalgHom.toLinearMap n).map f)
    (I.isoRightDerivedObj Γ n) (I'.isoRightDerivedObj Γ n) (zuckermanHomIso c hP X)
    (InjectiveResolution.isoRightDerivedObj_hom_naturality f I I' ψ.hom hψ Γ n)


end Multiplicities

theorem Cochain.IsCohomology.of_iso {J : Cochain.{u} P} {n : ℕ} {X Y : Representations.{u} P}
    (h : J.IsCohomology n X) (E : X ≅ Y) : J.IsCohomology n Y := by
  obtain ⟨Z, i, p, hi, hp, hinj, hrange, hsurj, hker⟩ := h
  let F : X.V ≃ₗ[ℂ] Y.V := (forgetLinear.mapIso E).toLinearEquiv
  have hF : F.toLinearMap = linearMap E.hom := rfl
  refine ⟨Z, i, F.toLinearMap.comp p, hi, ?_, hinj, hrange, F.surjective.comp hsurj, ?_⟩
  · rw [hF]
    exact intertwines_comp (morphism_intertwines E.hom) hp
  · exact (LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr F.injective)).trans hker

end ClassicalFPP.Representations

namespace ClassicalFPP.ProperThetaStableParabolic

open Langlands.RealCoveringGroups

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]

/-- The normalized right-derived construction uses the normalized parabolic coinduced module. -/
def rightCohomologicalInduction (n : ℕ) (Z : Representations.{u} Q.leviPair) :
    Representations.{u} P.pairCoordinates :=
  (Representations.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap n).obj (Q.normalizedCoinduced.{u, u, u} Z)

/-- The right-derived object represents the previously defined algebraic induction relation. -/
theorem isCohomologicallyInduced_iff_nonempty_iso_right (n : ℕ) (Z : Representations.{u} Q.leviPair)
    (X : Representations.{u} P.pairCoordinates) :
    Q.IsCohomologicallyInduced n Z X ↔ Nonempty (X ≅ Q.rightCohomologicalInduction n Z) := by
  have forward (Y : Representations.{u} P.pairCoordinates) (h : Q.IsCohomologicallyInduced n Z Y) :
      Nonempty (Y ≅ Q.rightCohomologicalInduction n Z) := by
    obtain ⟨W, M, hw, hm, hy⟩ := h
    obtain ⟨E⟩ := Q.normalizedInflation_nonempty_iso hw (Q.normalizedParabolic_isNormalizedInflation Z)
    obtain ⟨F⟩ := Representations.IsCoinduced.nonempty_iso hm (Q.normalizedCoinduced_isCoinduced.{u, u, u} Z) E
    let r := Q.restriction.toCoalgHom.toLinearMap
    obtain ⟨G⟩ := Representations.isDerivedZuckerman_nonempty_iso
      P.preservesBracket Q.ambient_preservesBracket r hy
    exact ⟨G ≪≫ (Representations.zuckermanDerived P.preservesBracket Q.ambient_preservesBracket r n).mapIso F⟩
  refine ⟨forward X, ?_⟩
  rintro ⟨E⟩
  obtain ⟨Y, hY⟩ := Q.exists_isCohomologicallyInduced.{u, u, u} Z n
  obtain ⟨F⟩ := forward Y hY
  obtain ⟨W, M, hw, hm, I, J, e, h, he, hy⟩ := hY
  exact ⟨W, M, hw, hm, I, J, e, h, he, hy.of_iso (F ≪≫ E.symm)⟩

end ClassicalFPP.ProperThetaStableParabolic
