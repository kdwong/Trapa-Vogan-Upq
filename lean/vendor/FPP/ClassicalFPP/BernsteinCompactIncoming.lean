import ClassicalFPP.CompactMultiplicityCoinvariants
import ClassicalFPP.BernsteinDerived
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.RightDerivedProjection
import ClassicalFPP.HomologyComparisonNaturality

noncomputable section

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {C g ι : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  [DecidableEq ι] {P : GKCoordinates C g} [P.Presentation]
  (hC : AlgebraicPointsSeparate C) (hfull : Function.Surjective P.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- The compact multiplicity equivalence is natural in the target joint module. -/
def compactCoinvariantHomIso :
    tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P ≅
    (linearCoyoneda ℂ _).obj (Opposite.op T) :=
  NatIso.ofComponents (fun X ↦ (compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ T X).toModuleIso)
    (by
      intro X Y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact compactCoinvariantHomEquiv_postcomp hC hfull D hD i₀ h₀ T X f z)


section Precomposition

variable {U U' : Representations.{u} P} [FiniteDimensional ℂ U.V] [FiniteDimensional ℂ U'.V]

/-- On compact coinvariants, precomposition is tensoring with the transpose of the source map. -/
def compactCoinvariantPrecomp (f : U ⟶ U') :
    tensorRight (finiteDualModule hC U') hC ⋙ coinvariantFunctor P ⟶
      tensorRight (finiteDualModule hC U) hC ⋙ coinvariantFunctor P :=
  Functor.whiskerRight (tensorRightFactorNatTrans hC (finiteDualModuleMap hC f)) (coinvariantFunctor P)

/-- The inverse compact multiplicity isomorphism commutes with precomposition. -/
theorem compactCoinvariantHomIso_inv_precomp (f : U ⟶ U') (V : Representations.{u} P) :
    ((linearCoyoneda ℂ _).map f.op).app V ≫
      (compactCoinvariantHomIso hC hfull D hD i₀ h₀ U).inv.app V =
    (compactCoinvariantHomIso hC hfull D hD i₀ h₀ U').inv.app V ≫
      (compactCoinvariantPrecomp hC f).app V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ψ
  let e := compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ U V
  let e' := compactCoinvariantHomEquiv hC hfull D hD i₀ h₀ U' V
  change e.symm (f ≫ ψ) = (coinvariantFunctor P).map
    (tensorRightFactorMap hC V (finiteDualModuleMap hC f)) (e'.symm ψ)
  apply e.injective
  rw [e.apply_symm_apply]
  exact ((compactCoinvariantHomEquiv_precomp hC hfull D hD i₀ h₀ U V f (e'.symm ψ)).trans
    (congrArg (f ≫ ·) (e'.apply_symm_apply ψ))).symm

end Precomposition

end ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate C) (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V] [EnoughProjectives (Representations.{u} Q)]

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "G" => tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P

/-- Compact multiplicities of derived Bernstein induction are computed by taking
coinvariants of the Bernstein image of a projective resolution, tensored with the dual compact type. -/
def bernsteinCompactHomIsoCoinvariantHomology (X : Representations.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    ModuleCat.of ℂ (T ⟶ (DInd n).obj X) ≅
      (((G).mapHomologicalComplex (.down ℕ)).obj
        (((Ind).mapHomologicalComplex (.down ℕ)).obj J.complex)).homology n := by
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  letI : Projective T := projective_of_full_compact hfull
    (CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC) T
  letI : F.PreservesHomology := projective_linearCoyoneda_preservesHomology T
  exact homologyComparisonIso J.complex n
    (bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n)
    (Functor.isoWhiskerLeft (Ind) (compactCoinvariantHomIso hC hfull D hD i₀ h₀ T).symm)

set_option maxHeartbeats 480000 in
/-- The computation of derived Bernstein multiplicities by a projective resolution
commutes with precomposition in the finite-dimensional compact source. -/
theorem bernsteinCompactHomIsoCoinvariantHomology_precomp {T' : Representations.{u} P}
    [FiniteDimensional ℂ T'.V] (f : T ⟶ T') (X : Representations.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    ((linearCoyoneda ℂ _).map f.op).app ((DInd n).obj X) ≫
      (bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
        hC hfull i₀ h₀ T X J n).hom =
    (bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
        hC hfull i₀ h₀ T' X J n).hom ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (compactCoinvariantPrecomp hC f)
          (ComplexShape.down ℕ)).app (((Ind).mapHomologicalComplex (ComplexShape.down ℕ)).obj J.complex)) n := by
  let hred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let _ : Projective T := projective_of_full_compact hfull hred T
  let _ : Projective T' := projective_of_full_compact hfull hred T'
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let F' := (linearCoyoneda ℂ _).obj (Opposite.op T')
  let _ : F.PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let _ : F'.PreservesHomology := projective_linearCoyoneda_preservesHomology T'
  let e := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n
  let η := Functor.isoWhiskerLeft (Ind) (compactCoinvariantHomIso hC hfull D hD i₀ h₀ T).symm
  let η' := Functor.isoWhiskerLeft (Ind) (compactCoinvariantHomIso hC hfull D hD i₀ h₀ T').symm
  let u : F' ⟶ F := (linearCoyoneda ℂ _).map f.op
  let v := Functor.whiskerLeft (Ind) (compactCoinvariantPrecomp hC f)
  exact homologyComparisonIso_naturality J.complex n e η η' u v
    (fun V ↦ compactCoinvariantHomIso_inv_precomp hC hfull D hD i₀ h₀ f ((Ind).obj V))

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The computation by coinvariants commutes with coefficient morphisms and
their lifts to projective resolutions. -/
theorem bernsteinCompactHomIsoCoinvariantHomology_naturality
    {X X' : Representations.{u} Q} (f : X ⟶ X') (J : ProjectiveResolution X)
    (J' : ProjectiveResolution X') (φ : ProjectiveResolution.Hom J J' f) (n : ℕ) :
    ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((DInd n).map f) ≫
      (bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
        hC hfull i₀ h₀ T X' J' n).hom =
    (bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
      hC hfull i₀ h₀ T X J n).hom ≫
      HomologicalComplex.homologyMap
        (((G).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (((Ind).mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom)) n := by
  let hred := CompactHecke.isLinearlyReductive_of_coalgebra_decomposition D hD i₀ h₀ hC
  let _ : Projective T := projective_of_full_compact hfull hred T
  let F := (linearCoyoneda ℂ _).obj (Opposite.op T)
  let _ : F.PreservesHomology := projective_linearCoyoneda_preservesHomology T
  let e := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X J n
  let e' := bernsteinDerived_isoResolution D hD hDfin S hS hSfin r hP hQ X' J' n
  let η := Functor.isoWhiskerLeft (Ind) (compactCoinvariantHomIso hC hfull D hD i₀ h₀ T).symm
  have hφ : φ.hom.f 0 ≫ J'.π.f 0 = J.π.f 0 ≫ f :=
    φ.hom_f_zero_comp_π_f_zero.trans
      (congrArg (fun a : X ⟶ X' ↦ J.π.f 0 ≫ a) (ChainComplex.single₀_map_f_zero f))
  exact homologyComparisonIso_map φ.hom n ((DInd n).map f) e e' η
    (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f J J' φ.hom hφ (Ind) n)


end ClassicalFPP.PairHecke
