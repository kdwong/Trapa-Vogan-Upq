import ClassicalFPP.ZuckermanTensorHom
import ClassicalFPP.HomologyComparisonComposition
import ClassicalFPP.ResolutionExt

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.RightDerived

private theorem projectionIsoObj_hom_eq
    {C D C' D' : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [Category C'] [Abelian C'] [Category D'] [Abelian D']
    [EnoughInjectives C] [EnoughInjectives C']
    {Γ : C ⥤ D} {Γ' : C' ⥤ D'} {A : D ⥤ D'} {B : C ⥤ C'}
    [Γ.Additive] [Γ'.Additive] [A.Additive] [B.Additive]
    [A.PreservesHomology] [B.PreservesHomology] [B.PreservesInjectiveObjects]
    (e : Γ ⋙ A ≅ B ⋙ Γ') {Y : C} (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (projectionIsoObj Γ A B e n I).hom =
      (homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ n) e).hom ≫
        ((mapInjectiveResolution B I).isoRightDerivedObj Γ' n).inv := by
  let a := A.mapIso (I.isoRightDerivedObj Γ n)
  let b := ((((Γ.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).sc n).mapHomologyIso A).symm
  let c := HomologicalComplex.homologyMapIso
    ((Functor.mapHomologicalComplexCompIso e (.up ℕ)).app I.cocomplex) n
  let d := ((mapInjectiveResolution B I).isoRightDerivedObj Γ' n).symm
  change a.hom ≫ b.hom ≫ c.hom ≫ d.hom = (a.hom ≫ b.hom ≫ c.hom) ≫ d.hom
  exact (congrArg (a.hom ≫ ·) (Category.assoc b.hom c.hom d.hom).symm).trans
    (Category.assoc a.hom (b.hom ≫ c.hom) d.hom).symm

end ClassicalFPP.RightDerived

namespace ClassicalFPP.Representations
universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (X : Representations.{u} P) [Projective X] [Projective (tensorProduct X T hC)]

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "RΓ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "T₀" => restrictCompact r T
local notation "X₀" => restrictCompact r X
local notation "XT" => tensorProduct X T hC
local instance zuckermanDerivedHomRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op X)
local notation "F'" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op (XT))
local notation "L" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op (X₀))
local notation "L'" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op (restrictCompact r (XT)))
local notation "σ" => ComplexShape.up ℕ
local notation "p" => zuckermanTensorDualIso r hC hB T hP
local notation "q" => zuckermanRestrictedTensorHomIso r hC hB T X
local notation "u₀" => tensorRightHomIso hC X T

attribute [local instance] preservesHomology_comp

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition and the derived Zuckerman tensor projection agree with termwise
transposition on the injective-resolution computation of multiplicities. -/
theorem zuckermanDerivedTensorHomIso_square (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (u₀).hom.app ((RΓ n).obj Y) ≫
        (F).map (zuckermanDerivedTensorDualIsoObj r hC hB T hP hQ Y I n).hom ≫
        (zuckermanDerivedHomIso hP hQ r X ((G₀).obj Y)
          (zuckermanTensorDualResolution r hB T Y I) n).hom =
      (zuckermanDerivedHomIso hP hQ r (XT) Y I n).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex (q).hom (σ)).app I.cocomplex) n := by
  let _ := enoughInjectives hQ
  let _ : (F).PreservesHomology := projective_linearCoyoneda_preservesHomology X
  let _ : (F').PreservesHomology := projective_linearCoyoneda_preservesHomology (XT)
  let I₀ := zuckermanTensorDualResolution r hB T Y I
  let e := I.isoRightDerivedObj (Γ) n
  let e' := I₀.isoRightDerivedObj (Γ) n
  let τ := zuckermanHomIso r hP X
  let τ' := zuckermanHomIso r hP (XT)
  let η := (Functor.associator (Γ) (G) (F)).symm ≪≫ Functor.isoWhiskerRight (p) (F) ≪≫
    Functor.associator (G₀) (Γ) (F) ≪≫ Functor.isoWhiskerLeft (G₀) τ
  have hc :
      (F).map ((homologyComparisonIso I.cocomplex n e (p)).hom ≫ e'.inv) ≫
          (homologyComparisonIso I₀.cocomplex n e' τ).hom =
        (homologyComparisonIso I.cocomplex n e η).hom :=
    homologyComparisonIso_comp I.cocomplex n e e' (p) τ
  have hs (V : Representations.{u} Q) :
      (u₀).hom.app ((Γ).obj V) ≫ η.hom.app V = τ'.hom.app V ≫ (q).hom.app V := by
    simpa [η, τ, τ'] using zuckermanTensorHomIso_square r hC hB T hP X V
  have hn : (u₀).hom.app ((RΓ n).obj Y) ≫ (homologyComparisonIso I.cocomplex n e η).hom =
      (homologyComparisonIso I.cocomplex n e τ').hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (q).hom (σ)).app I.cocomplex) n :=
    homologyComparisonIso_naturality I.cocomplex n e η τ' (u₀).hom (q).hom hs
  have hp :
      (zuckermanDerivedTensorDualIsoObj r hC hB T hP hQ Y I n).hom =
        (homologyComparisonIso I.cocomplex n e (p)).hom ≫ e'.inv := by
    let _ : (G₀).PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
        (tensorDualAdjunction hB (T₀))
    exact RightDerived.projectionIsoObj_hom_eq (p) I n
  have hA : (zuckermanDerivedHomIso hP hQ r (XT) Y I n).hom =
      (homologyComparisonIso I.cocomplex n e τ').hom := rfl
  have hA₀ : (zuckermanDerivedHomIso hP hQ r X ((G₀).obj Y) I₀ n).hom =
      (homologyComparisonIso I₀.cocomplex n e' τ).hom := rfl
  have hLeft := congrArg (fun f ↦ (u₀).hom.app ((RΓ n).obj Y) ≫ f)
    ((congrArg₂ (fun f g ↦ (F).map f ≫ g) hp hA₀).trans hc)
  have hRight := congrArg (fun f ↦ f ≫ HomologicalComplex.homologyMap
    ((NatTrans.mapHomologicalComplex (q).hom (σ)).app I.cocomplex) n) hA
  refine hLeft.trans ?_
  exact hn.trans hRight.symm

variable [HasExt.{u} (Representations.{u} Q)]

omit [Projective X] [Projective (tensorProduct X T hC)] in
/-- The Ext tensor transposition obtained by applying equivariant Hom to an injective resolution. -/
def zuckermanRestrictedTensorExtIso (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    ModuleCat.of ℂ (Abelian.Ext (restrictCompact r (XT)) Y n) ≅
      ModuleCat.of ℂ (Abelian.Ext (X₀) ((G₀).obj Y) n) :=
  (injectiveHomologyIsoExt I (restrictCompact r (XT)) n).symm ≪≫
    HomologicalComplex.homologyMapIso ((NatIso.mapHomologicalComplex (q) (σ)).app I.cocomplex) n ≪≫
    injectiveHomologyIsoExt (zuckermanTensorDualResolution r hB T Y I) (X₀) n

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived Zuckerman multiplicity comparison intertwines injective Ext transposition. -/
theorem zuckermanDerivedTensorExtIso_square (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (u₀).hom.app ((RΓ n).obj Y) ≫
        (F).map (zuckermanDerivedTensorDualIsoObj r hC hB T hP hQ Y I n).hom ≫
        (zuckermanDerivedHomIso hP hQ r X ((G₀).obj Y)
          (zuckermanTensorDualResolution r hB T Y I) n ≪≫
          injectiveHomologyIsoExt (zuckermanTensorDualResolution r hB T Y I) (X₀) n).hom =
      (zuckermanDerivedHomIso hP hQ r (XT) Y I n ≪≫
          injectiveHomologyIsoExt I (restrictCompact r (XT)) n).hom ≫
        (zuckermanRestrictedTensorExtIso r hC hB T X Y I n).hom := by
  let I₀ := zuckermanTensorDualResolution r hB T Y I
  let E := injectiveHomologyIsoExt (R := ℂ) I (restrictCompact r (XT)) n
  let E₀ := injectiveHomologyIsoExt (R := ℂ) I₀ (X₀) n
  let m := HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex (q).hom (σ)).app I.cocomplex) n
  let projection := (F).map (zuckermanDerivedTensorDualIsoObj r hC hB T hP hQ Y I n).hom
  let A := zuckermanDerivedHomIso hP hQ r (XT) Y I n
  let A₀ := zuckermanDerivedHomIso hP hQ r X ((G₀).obj Y) I₀ n
  change (u₀).hom.app ((RΓ n).obj Y) ≫ projection ≫ (A₀.hom ≫ E₀.hom) =
    (A.hom ≫ E.hom) ≫ E.inv ≫ m ≫ E₀.hom
  have h : (u₀).hom.app ((RΓ n).obj Y) ≫ projection ≫ A₀.hom = A.hom ≫ m :=
    zuckermanDerivedTensorHomIso_square r hC hB T hP hQ X Y I n
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (· ≫ E₀.hom) h

end ClassicalFPP.Representations
