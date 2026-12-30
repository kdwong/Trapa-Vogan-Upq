import SharedGK.Modules.Basic
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory

namespace ClassicalFPP

/-- A square commutes if its images under the two adjunction correspondences
commute. -/
theorem adjunction_square_of_mates {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
    {X X' : C} {Y Y' : D} (u : X ⟶ G.obj Y) (v : X' ⟶ G.obj Y')
    (p : X ⟶ X') (q : Y ⟶ Y')
    (h : (a.homEquiv X Y).symm u ≫ q = F.map p ≫ (a.homEquiv X' Y').symm v) :
    u ≫ G.map q = p ≫ v := by
  apply (a.homEquiv X Y').symm.injective
  exact (a.homEquiv_naturality_right_symm u q).trans
    (h.trans (a.homEquiv_naturality_left_symm p v).symm)

private def dualRestrictionRightOpIso
    {C D : Type*} [Category* C] [Category* D]
    {R F : C ⥤ D} {H : Cᵒᵖ ⥤ C} {L : Dᵒᵖ ⥤ D}
    (η : H ⋙ R ≅ F.op ⋙ L) : H.rightOp ⋙ R.op ≅ F ⋙ L.rightOp :=
  (Functor.rightOpComp H R).symm ≪≫ (show (H ⋙ R).rightOp ≅ (F.op ⋙ L).rightOp from
    { hom := η.inv.rightOp, inv := η.hom.rightOp
      hom_inv_id := by rw [← NatTrans.rightOp_comp, Iso.hom_inv_id, NatTrans.rightOp_id]
      inv_hom_id := by rw [← NatTrans.rightOp_comp, Iso.inv_hom_id, NatTrans.rightOp_id] }) ≪≫
    (show (F.op ⋙ L).rightOp ≅ F ⋙ L.rightOp from Iso.refl _)

/-- A comparison between restriction of a dual and duality after restriction gives
the dual-induction comparison by uniqueness of right adjoints. -/
def dualInductionComparison
    {C D : Type*} [Category* C] [Category* D]
    {I : D ⥤ C} {R F : C ⥤ D} {Z : D ⥤ C}
    {H : Cᵒᵖ ⥤ C} {L : Dᵒᵖ ⥤ D}
    (hI : I ⊣ R) (hF : F ⊣ Z) (hH : H.rightOp ⊣ H) (hL : L.rightOp ⊣ L)
    (η : H ⋙ R ≅ F.op ⋙ L) :
    I.op ⋙ H ≅ L ⋙ Z :=
  Adjunction.rightAdjointUniq ((hH.comp hI.op).ofNatIsoLeft (dualRestrictionRightOpIso η))
    (hF.comp hL)

/-- Under the adjunctions for restriction and duality, the induction comparison
is the Bernstein transpose followed by the comparison of restricted duals. -/
theorem dualInductionComparison_transpose
    {C D : Type*} [Category* C] [Category* D]
    {I : D ⥤ C} {R F : C ⥤ D} {Z : D ⥤ C}
    {H : Cᵒᵖ ⥤ C} {L : Dᵒᵖ ⥤ D}
    (hI : I ⊣ R) (hF : F ⊣ Z) (hH : H.rightOp ⊣ H) (hL : L.rightOp ⊣ L)
    (η : H ⋙ R ≅ F.op ⋙ L) (X : C) (Y : Dᵒᵖ) (f : X ⟶ H.obj (I.op.obj Y)) :
    (((hF.comp hL).homEquiv X Y).symm
        (f ≫ (dualInductionComparison hI hF hH hL η).hom.app Y)).unop =
      hI.homEquiv Y.unop (H.obj (.op X)) ((hH.homEquiv X (I.op.obj Y)).symm f).unop ≫
        η.hom.app (.op X) := by
  let a := (hH.comp hI.op).ofNatIsoLeft (dualRestrictionRightOpIso η)
  let b := hF.comp hL
  change (((b.homEquiv X Y).symm (f ≫ (a.rightAdjointUniq b).hom.app Y)).unop) = _
  have h : (b.homEquiv X Y).symm (f ≫ (a.rightAdjointUniq b).hom.app Y) =
      (a.homEquiv X Y).symm f := by
    rw [b.homEquiv_naturality_left_symm, a.homEquiv_counit]
    exact congrArg ((F ⋙ L.rightOp).map f ≫ ·)
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a b Y)
  rw [h, Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv]
  simp only [Equiv.symm_trans_apply]
  have hop (g : H.rightOp.obj X ⟶ I.op.obj Y) :
      ((hI.op.homEquiv (H.rightOp.obj X) Y).symm g).unop = hI.homEquiv _ _ g.unop := by
    rw [hI.op.homEquiv_counit, hI.homEquiv_unit]
    rfl
  let g := (hH.homEquiv X (I.op.obj Y)).symm f
  change ((hI.op.homEquiv (H.rightOp.obj X) Y).symm g).unop ≫
    ((dualRestrictionRightOpIso η).inv.app X).unop = _
  rw [hop]
  congr 1
  simp [dualRestrictionRightOpIso]

end ClassicalFPP

