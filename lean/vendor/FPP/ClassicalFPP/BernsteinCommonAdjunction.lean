import ClassicalFPP.BernsteinCommonHom

noncomputable section
open CategoryTheory ClassicalFPP.Representations

namespace ClassicalFPP.PairHecke
universe u v w
variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι] [DecidableEq κ]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Res" => restrictCompactFunctor r

variable {A : Type v} [Category.{w} A]
  {F : Representations.{u} P ⥤ A} {R : A ⥤ Representations.{u} P} (a : F ⊣ R)
  (hR : ∀ W, HasCommonCompactUnit D hD hDfin hP (R.obj W))

/-- An adjunction whose right adjoint has common compact identities composes with Bernstein
induction using ordinary compact restriction. -/
def bernsteinCommonAdjunction : (Ind) ⋙ F ⊣ R ⋙ (Res) := by
  let E (X : Representations.{u} Q) (W : A) :=
    (bernsteinHomEquivOfCommonUnit D hD hDfin S hS hSfin r hP hQ (R.obj W) (hR W) X).toEquiv
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun X W ↦ (a.homEquiv ((Ind).obj X) W).trans (E X W)
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }
  · intro X' X W f g
    change (a.homEquiv ((Ind).obj X') W).symm ((E X' W).symm (f ≫ g)) =
      F.map ((Ind).map f) ≫ (a.homEquiv ((Ind).obj X) W).symm ((E X W).symm g)
    rw [← a.homEquiv_naturality_left_symm]
    apply congrArg (a.homEquiv ((Ind).obj X') W).symm
    apply (E X' W).injective
    rw [Equiv.apply_symm_apply]
    have h := bernsteinHomEquivOfCommonUnit_precomp D hD hDfin S hS hSfin r hP hQ
      (R.obj W) (hR W) X f ((E X W).symm g)
    exact ((show E X' W ((Ind).map f ≫ (E X W).symm g) = f ≫ E X W ((E X W).symm g)
      from h).trans (congrArg (fun z ↦ f ≫ z) ((E X W).apply_symm_apply g))).symm
  · intro X W W' f g
    change E X W' (a.homEquiv ((Ind).obj X) W' (f ≫ g)) =
      E X W (a.homEquiv ((Ind).obj X) W f) ≫ (Res).map (R.map g)
    rw [a.homEquiv_naturality_right]
    exact bernsteinHomEquivOfCommonUnit_postcomp D hD hDfin S hS hSfin r hP hQ
      (R.obj W) (hR W) X (hR W') (a.homEquiv ((Ind).obj X) W f) (R.map g)

end ClassicalFPP.PairHecke
