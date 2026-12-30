import ClassicalFPP.RightDerivedRestrictionEndomorphism
import Mathlib.CategoryTheory.Simple

/-! Central endomorphisms, adjunctions and right derived functors in Lemma 10.1. -/
noncomputable section
open CategoryTheory
namespace ClassicalFPP.SectionTen

variable {C D : Type*} [Category C] [Category D]

/-- The analogous intertwining identity for the right adjoint. -/
theorem central_right_adjoint {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (a : 𝟭 C ⟶ 𝟭 C) (b : 𝟭 D ⟶ 𝟭 D)
    (h : ∀ X, F.map (a.app X) = b.app (F.obj X)) (Y : D) :
    G.map (b.app Y) = a.app (G.obj Y) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h]
  exact (adj.counit.naturality (b.app Y)).trans (b.naturality (adj.counit.app Y))

set_option backward.isDefEq.respectTransparency false in
/-- A compatible central endomorphism acts in every derived degree. -/
theorem central_right_derived [Abelian C] [Abelian D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] (a : 𝟭 C ⟶ 𝟭 C) (b : 𝟭 D ⟶ 𝟭 D)
    (h : ∀ X, F.map (a.app X) = b.app (F.obj X)) (n : ℕ) (X : C) :
    (F.rightDerived n).map (a.app X) = b.app ((F.rightDerived n).obj X) := by
  let e : F ⋙ 𝟭 D ≅ 𝟭 C ⋙ F := F.rightUnitor ≪≫ F.leftUnitor.symm
  have he (Y : C) : b.app (F.obj Y) ≫ e.hom.app Y =
      e.hom.app Y ≫ F.map (a.app Y) := by simp [e, h]
  let k := (RightDerived.projectionIso F (𝟭 D) (𝟭 C) e n).hom.app X
  have hk : b.app ((F.rightDerived n).obj X) ≫ k = k ≫ (F.rightDerived n).map (a.app X) :=
    RightDerived.projectionIso_endomorphism_naturality e b a he X n
  exact (cancel_epi k).mp (hk.symm.trans (b.naturality k).symm)

/-- A nonzero value of an additive functor reflects equality of endomorphisms
of a simple object. No choice of a central character is needed. -/
theorem faithful_on_simple [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
    {X : C} [Simple X] (hne : 𝟙 (F.obj X) ≠ 0) (f g : X ⟶ X)
    (h : F.map f = F.map g) : f = g := by
  by_contra hn
  have := epi_of_nonzero_to_simple (sub_ne_zero.mpr hn)
  have := isIso_of_epi_of_nonzero (sub_ne_zero.mpr hn)
  have hz : F.map (f - g) = 0 := by rw [Functor.map_sub, h, sub_self]
  apply hne
  apply (cancel_mono (F.map (f-g))).mp
  simp [hz]

end ClassicalFPP.SectionTen
