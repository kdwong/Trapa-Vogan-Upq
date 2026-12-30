import ClassicalFPP.SectionTenSummand
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Comparison of right adjoints on the summand with trivial central action. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionTen

section Comparison
variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {F : A ⥤ B} {F' : B ⥤ A} {G : C ⥤ D} {G' : D ⥤ C}
  {P : A ⥤ C} {P' : C ⥤ A} {Q : B ⥤ D} {Q' : D ⥤ B}

/-- A commutative square of restrictions gives the comparison of the
two right adjoints once the upstairs functor preserves the specified summand. -/
def right_comparison (p : P ⊣ P') (q : Q ⊣ Q') (f : F ⊣ F') (g : G ⊣ G')
    (hp : P.FullyFaithful) (hq : Q.FullyFaithful) (e : F ⋙ Q ≅ P ⋙ G)
    (h : ∀ Y, P.essImage (G'.obj (Q.obj Y))) :
    F' ⋙ P ≅ Q ⋙ G' := by
  have := hp.faithful
  have := hp.full
  have := hq.faithful
  have := hq.full
  let u : Q' ⋙ F' ≅ G' ⋙ P' :=
    Adjunction.rightAdjointUniq ((f.comp q).ofNatIsoLeft e) (p.comp g)
  let v : (Q ⋙ G') ⋙ P' ⋙ P ⟶ Q ⋙ G' :=
    Functor.whiskerLeft (Q ⋙ G') p.counit ≫ (Q ⋙ G').rightUnitor.hom
  have hv (Y : B) : IsIso (v.app Y) := by
    have : IsIso (p.counit.app (G'.obj (Q.obj Y))) :=
      p.isIso_counit_app_iff_mem_essImage.mpr (h Y)
    change IsIso (p.counit.app (G'.obj (Q.obj Y)) ≫ 𝟙 _)
    infer_instance
  have : IsIso v := NatIso.isIso_of_isIso_app v
  exact (F' ⋙ P).leftUnitor.symm ≪≫ Functor.isoWhiskerRight (asIso q.unit) (F' ⋙ P) ≪≫
    (Functor.associator Q Q' (F' ⋙ P)) ≪≫
    Functor.isoWhiskerLeft Q ((Functor.associator Q' F' P).symm ≪≫ Functor.isoWhiskerRight u P ≪≫
      Functor.associator G' P' P) ≪≫
    (Functor.associator Q G' (P' ⋙ P)).symm ≪≫ asIso v

end Comparison

variable {K L g : Type} [Group K] [Group L] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {J : HarishChandraPair L g}
  {r : J.CompactMap H}

theorem CentralQuotient.injectives (q : CentralQuotient r) :
    r.restrict.PreservesInjectiveObjects where
  injective_obj {I} _hi := injective_summand r.restrict q.projection q.fullyFaithful
    q.idempotent (fun X ↦ (q.projection_id X).trans (q.image X).symm) I

end ClassicalFPP.SectionTen
