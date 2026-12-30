import ClassicalFPP.BernsteinTensorCoinvariants
import ClassicalFPP.BernsteinCompactIncoming
import ClassicalFPP.RelativePairCoinvariantHomology
import ClassicalFPP.LeftDerivedProjection

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule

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
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  [FiniteDimensional ℂ g] [EnoughProjectives (Representations.{u} Q)]
  (hfull : Function.Surjective P.inclusion)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (H : LieSubalgebra ℂ g) (M : GKCoordinates B H) [M.Presentation]
  (hi : (H.incl.toLinearMap.rTensor B).comp M.adjoint.coact = Q.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp M.inclusion = Q.inclusion)
  (hder : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (hM : Function.Surjective M.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "DInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "G" => tensorRight (finiteDualModule hC T) hC ⋙ coinvariantFunctor P

/-- Compact multiplicities of derived Bernstein induction are computed by compact
relative Lie algebra homology with the tensor of the inducing coefficient and the restricted contragredient. -/
def bernsteinCompactHomIsoRelativeHomology (X : Representations.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    letI : FiniteDimensional ℂ (restrictCompact r T).V :=
      inferInstanceAs (FiniteDimensional ℂ T.V)
    ModuleCat.of ℂ (T ⟶ (DInd n).obj X) ≅
      (LieCochain.compactPairRelativeChainComplex H Q M hQ hi hB
        ((tensorRight (finiteDualModule hB (restrictCompact r T)) hB).obj X)).homology n := by
  letI : FiniteDimensional ℂ (restrictCompact r T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  let U := finiteDualModule hB (restrictCompact r T)
  letI : (tensorRight U hB).PreservesProjectiveObjects :=
    tensorRight_preservesProjectiveObjects hB U
  let J' := (tensorRight U hB).mapProjectiveResolution J
  let e := bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
  let eJ := (Functor.mapHomologicalComplexCompIso e (.down ℕ)).app J.complex
  exact bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ hC hfull i₀ h₀ T X J n ≪≫
    HomologicalComplex.homologyMapIso eJ n ≪≫
    LieCochain.relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM l hl h₁ _ J' n


set_option maxHeartbeats 1050000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative-homology computation of Bernstein multiplicities commutes
with precomposition in the compact type. -/
theorem bernsteinCompactHomIsoRelativeHomology_precomp {T' : Representations.{u} P}
    [FiniteDimensional ℂ T'.V] (a : T ⟶ T') (X : Representations.{u} Q)
    (J : ProjectiveResolution X) (n : ℕ) :
    let _ : FiniteDimensional ℂ ((restrictCompactFunctor r).obj T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
    let _ : FiniteDimensional ℂ ((restrictCompactFunctor r).obj T').V := inferInstanceAs (FiniteDimensional ℂ T'.V)
    ((linearCoyoneda ℂ _).map a.op).app ((DInd n).obj X) ≫
      (bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ hC hB
        T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X J n).hom =
    (bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ hC hB
        T' hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X J n).hom ≫
      HomologicalComplex.homologyMap
        (LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB
          (tensorRightFactorMap hB X (finiteDualModuleMap hB ((restrictCompactFunctor r).map a)))) n := by
  let _ : FiniteDimensional ℂ ((restrictCompactFunctor r).obj T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let _ : FiniteDimensional ℂ ((restrictCompactFunctor r).obj T').V := inferInstanceAs (FiniteDimensional ℂ T'.V)
  let U₀ := finiteDualModule hB ((restrictCompactFunctor r).obj T)
  let U₁ := finiteDualModule hB ((restrictCompactFunctor r).obj T')
  let _ : (tensorRight U₀ hB).PreservesProjectiveObjects := tensorRight_preservesProjectiveObjects hB U₀
  let _ : (tensorRight U₁ hB).PreservesProjectiveObjects := tensorRight_preservesProjectiveObjects hB U₁
  let J₀ := (tensorRight U₀ hB).mapProjectiveResolution J
  let J₁ := (tensorRight U₁ hB).mapProjectiveResolution J
  let aᵣ := (restrictCompactFunctor r).map a
  let d : U₁ ⟶ U₀ := finiteDualModuleMap hB aᵣ
  let ψ := LeftDerived.mapProjectiveResolutionHom J (tensorRightFactorNatTrans hB d)
  let v := ((coinvariantFunctor Q).mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.hom
  let w := LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB (tensorRightFactorMap hB X d)
  let u := (NatTrans.mapHomologicalComplex (compactCoinvariantPrecomp hC a) (ComplexShape.down ℕ)).app
    (((Ind).mapHomologicalComplex (ComplexShape.down ℕ)).obj J.complex)
  let e₀ := bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
  let e₁ := bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T'
  let E₀ := (Functor.mapHomologicalComplexCompIso e₀ (ComplexShape.down ℕ)).app J.complex
  let E₁ := (Functor.mapHomologicalComplexCompIso e₁ (ComplexShape.down ℕ)).app J.complex
  let A₀ := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T X J n
  let A₁ := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T' X J n
  let C₀ := LieCochain.relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM l hl h₁ _ J₀ n
  let C₁ := LieCochain.relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM l hl h₁ _ J₁ n
  let p := ((linearCoyoneda ℂ _).map a.op).app ((DInd n).obj X)
  have hA : p ≫ A₀.hom = A₁.hom ≫ HomologicalComplex.homologyMap u n :=
    bernsteinCompactHomIsoCoinvariantHomology_precomp D hD hDfin S hS hSfin r hP hQ hC hfull i₀ h₀ T a X J n
  have hE : u ≫ E₀.hom = E₁.hom ≫ v := by
    apply HomologicalComplex.hom_ext
    intro j
    exact congrArg (fun η ↦ η.app (J.complex.X j))
      (bernsteinTensorCoinvariantIso_precomp D hD hDfin S hS hSfin r hP hQ hC hB T a)
  have hB₀ : HomologicalComplex.homologyMap u n ≫ HomologicalComplex.homologyMap E₀.hom n =
      HomologicalComplex.homologyMap E₁.hom n ≫ HomologicalComplex.homologyMap v n :=
    (HomologicalComplex.homologyMap_comp u E₀.hom n).symm.trans
      ((congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hE).trans
        (HomologicalComplex.homologyMap_comp E₁.hom v n))
  have hC : HomologicalComplex.homologyMap v n ≫ C₀.hom =
      C₁.hom ≫ HomologicalComplex.homologyMap w n :=
    LieCochain.relativePairCoinvariantHomologyIso_naturality H Q M hQ hi hB hinc hder hM l hl h₁
      (tensorRightFactorMap hB X d) J₁ J₀ ψ n
  change p ≫ A₀.hom ≫ HomologicalComplex.homologyMap E₀.hom n ≫ C₀.hom =
    (A₁.hom ≫ HomologicalComplex.homologyMap E₁.hom n ≫ C₁.hom) ≫ HomologicalComplex.homologyMap w n
  simp only [Category.assoc, reassoc_of% hA, reassoc_of% hB₀, hC]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative-homology calculation commutes with a morphism of inducing
coefficients and any lift to projective resolutions. -/
theorem bernsteinCompactHomIsoRelativeHomology_naturality
    {X X' : Representations.{u} Q} (f : X ⟶ X') (J : ProjectiveResolution X)
    (J' : ProjectiveResolution X') (φ : ProjectiveResolution.Hom J J' f) (n : ℕ) :
    letI : FiniteDimensional ℂ (restrictCompact r T).V :=
      inferInstanceAs (FiniteDimensional ℂ T.V)
    ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((DInd n).map f) ≫
      (bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ hC hB
        T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X' J' n).hom =
    (bernsteinCompactHomIsoRelativeHomology D hD hDfin S hS hSfin r hP hQ hC hB
      T hfull i₀ h₀ H M hi hinc hder hM l hl h₁ X J n).hom ≫
      HomologicalComplex.homologyMap
        (LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB
          ((tensorRight (finiteDualModule hB (restrictCompact r T)) hB).map f)) n := by
  let _ : FiniteDimensional ℂ (restrictCompact r T).V :=
    inferInstanceAs (FiniteDimensional ℂ T.V)
  let U := finiteDualModule hB (restrictCompact r T)
  let F₀ := tensorRight U hB
  let _ : F₀.PreservesProjectiveObjects := tensorRight_preservesProjectiveObjects hB U
  let J₀ := F₀.mapProjectiveResolution J
  let J₁ := F₀.mapProjectiveResolution J'
  let ψ := LeftDerived.mapResolutionHom F₀ f J J' φ
  let u := ((G).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (((Ind).mapHomologicalComplex (ComplexShape.down ℕ)).map φ.hom)
  let v := ((coinvariantFunctor Q).mapHomologicalComplex (ComplexShape.down ℕ)).map ψ.hom
  let w := LieCochain.compactPairRelativeCoefficientChainMap H Q M hQ hi hB (F₀.map f)
  let e := bernsteinTensorCoinvariantIso D hD hDfin S hS hSfin r hP hQ hC hB T
  let E₀ := (Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).app J.complex
  let E₁ := (Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).app J'.complex
  let A₀ := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T X J n
  let A₁ := bernsteinCompactHomIsoCoinvariantHomology D hD hDfin S hS hSfin r hP hQ
    hC hfull i₀ h₀ T X' J' n
  let C₀ := LieCochain.relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM
    l hl h₁ _ J₀ n
  let C₁ := LieCochain.relativePairCoinvariantHomologyIso H Q M hQ hi hB hinc hder hM
    l hl h₁ _ J₁ n
  have hA : ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((DInd n).map f) ≫ A₁.hom =
      A₀.hom ≫ HomologicalComplex.homologyMap u n :=
    bernsteinCompactHomIsoCoinvariantHomology_naturality D hD hDfin S hS hSfin r hP hQ
      hC hfull i₀ h₀ T f J J' φ n
  have hE : u ≫ E₁.hom = E₀.hom ≫ v :=
    (Functor.mapHomologicalComplexCompIso e (ComplexShape.down ℕ)).hom.naturality φ.hom
  have hB₀ : HomologicalComplex.homologyMap u n ≫ HomologicalComplex.homologyMap E₁.hom n =
      HomologicalComplex.homologyMap E₀.hom n ≫ HomologicalComplex.homologyMap v n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun a ↦ HomologicalComplex.homologyMap a n) hE
  have hC₀ : HomologicalComplex.homologyMap v n ≫ C₁.hom =
      C₀.hom ≫ HomologicalComplex.homologyMap w n :=
    LieCochain.relativePairCoinvariantHomologyIso_naturality H Q M hQ hi hB hinc hder hM
      l hl h₁ (F₀.map f) J₀ J₁ ψ n
  change ((linearCoyoneda ℂ _).obj (Opposite.op T)).map ((DInd n).map f) ≫
      A₁.hom ≫ HomologicalComplex.homologyMap E₁.hom n ≫ C₁.hom =
    (A₀.hom ≫ HomologicalComplex.homologyMap E₀.hom n ≫ C₀.hom) ≫
      HomologicalComplex.homologyMap w n
  exact ((CommSq.mk hA).vert_comp ((CommSq.mk hB₀).vert_comp (CommSq.mk hC₀))).w


end ClassicalFPP.PairHecke
