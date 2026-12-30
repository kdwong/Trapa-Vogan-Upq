import SharedGK.Modules.Basic
import Mathlib.CategoryTheory.Abelian.RightDerived

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP.RightDerived

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]

private def identityNatTransCochainMap (η : 𝟭 C ⟶ 𝟭 C) (K : CochainComplex C ℕ) : K ⟶ K where
  f j := η.app (K.X j)
  comm' i j _ := (η.naturality (K.d i j)).symm

/-- A natural endomorphism of the identity acts on cohomology by its
termwise action on the original complex. -/
theorem identityNatTrans_homology (η : 𝟭 C ⟶ 𝟭 C)
    (K : CochainComplex C ℕ) (n : ℕ) :
    HomologicalComplex.homologyMap (identityNatTransCochainMap η K) n =
      η.app (K.homology n) := by
  change ShortComplex.homologyMap ((K.sc n).mapNatTrans η) = η.app (K.sc n).homology
  rw [ShortComplex.homologyMap_mapNatTrans]
  let e : (K.sc n).homology ≅ (K.sc n).homology := (K.sc n).mapHomologyIso (𝟭 C)
  change e.hom ≫ η.app (K.sc n).homology ≫ e.inv = η.app (K.sc n).homology
  have he : e.hom ≫ η.app (K.sc n).homology = η.app (K.sc n).homology ≫ e.hom :=
    η.naturality e.hom
  rw [← Category.assoc, he, Category.assoc, e.hom_inv_id]
  exact Category.comp_id _

variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- A central natural endomorphism annihilating a coefficient object also
annihilates its right derived images whenever the original functor
intertwines the two central natural endomorphisms. The injective resolution
is not assumed to lie in an infinitesimal-character subcategory. -/
theorem rightDerived_preserves_central_annihilator
    (η : 𝟭 C ⟶ 𝟭 C) (θ : 𝟭 D ⟶ 𝟭 D)
    (h : ∀ X, F.map (η.app X) = θ.app (F.obj X))
    (X : C) (hX : η.app X = 0) (n : ℕ) :
    θ.app ((F.rightDerived n).obj X) = 0 := by
  let I := InjectiveResolution.of X
  let a := identityNatTransCochainMap η I.cocomplex
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e := I.isoRightDerivedObj F n
  have ha : (F.mapHomologicalComplex (.up ℕ)).map a =
      identityNatTransCochainMap θ K :=
    HomologicalComplex.hom_ext _ _ (fun j ↦ h (I.cocomplex.X j))
  have hh : HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℕ)).map a) n = θ.app (K.homology n) := by
    rw [ha]
    exact identityNatTrans_homology θ K n
  have hn := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (η.app X) I I a (η.naturality (I.ι.f 0)) F n
  change (F.rightDerived n).map (η.app X) ≫ e.hom =
    e.hom ≫ HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (.up ℕ)).map a) n at hn
  have hz : (F.rightDerived n).map (0 : X ⟶ X) = 0 := by
    have hz := InjectiveResolution.isoRightDerivedObj_hom_naturality
      (0 : X ⟶ X) I I 0 (by
        simp only [HomologicalComplex.zero_f]
        exact (comp_zero).trans (zero_comp).symm) F n
    apply (cancel_mono e.hom).mp
    simpa only [Functor.comp_map, Functor.map_zero, comp_zero, zero_comp] using hz
  rw [hh, hX, hz, zero_comp] at hn
  apply (cancel_mono e.hom).mp
  simpa only [Functor.id_map, zero_comp] using
    (θ.naturality e.hom).symm.trans hn.symm

end ClassicalFPP.RightDerived
