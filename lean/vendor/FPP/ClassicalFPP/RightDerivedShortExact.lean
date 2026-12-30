import ClassicalFPP.FiniteDegreeTotalDerived
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace ClassicalFPP.RightDerived

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The distinguished triangle of a short exact sequence of objects in
degree zero, regarded in the bounded below derived category. -/
private def boundedSingleTriangle (S : ShortComplex C) (hS : S.ShortExact) : Triangle (Plus C) :=
  let i : Plus C ⥤ DerivedCategory C := Plus.ι
  let F := Plus.singleFunctor C 0
  Triangle.mk (F.map S.f) (F.map S.g)
    (i.preimage (hS.singleδ ≫ (i.commShiftIso (1 : ℤ)).inv.app (F.obj S.X₁)))

private theorem boundedSingleTriangle_distinguished (S : ShortComplex C) (hS : S.ShortExact) :
    boundedSingleTriangle S hS ∈ distTriang (Plus C) := by
  let i : Plus C ⥤ DerivedCategory C := Plus.ι
  let T := boundedSingleTriangle S hS
  apply (i.map_distinguished_iff T).mp
  refine isomorphic_distinguished hS.singleTriangle hS.singleTriangle_distinguished _ ?_
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    have hid := (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id ((i.mapTriangle.obj T).obj₁)
    rw [hid, Category.comp_id]
    let F := Plus.singleFunctor C 0
    let e := i.commShiftIso (1 : ℤ)
    change i.map (i.preimage (X := F.obj S.X₃)
      (Y := (shiftFunctor (Plus C) (1 : ℤ)).obj (F.obj S.X₁))
      (hS.singleδ ≫ e.inv.app (F.obj S.X₁))) ≫
      e.hom.app (F.obj S.X₁) = hS.singleδ
    rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    let δ₀ : i.obj (F.obj S.X₃) ⟶
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).obj (i.obj (F.obj S.X₁)) := hS.singleδ
    change δ₀ ≫ 𝟙 _ = δ₀
    exact Category.comp_id δ₀

variable (F : C ⥤ D) [F.Additive]

private def derivedSingleTriangle (S : ShortComplex C) (hS : S.ShortExact) : Triangle (DerivedCategory D) :=
  (totalOnInjectives F ⋙ (Plus.ι : Plus D ⥤ DerivedCategory D)).mapTriangle.obj
    (boundedSingleTriangle S hS)
local notation "H" n:arg => DerivedCategory.homologyFunctor D n

private theorem derivedSingleTriangle_distinguished (S : ShortComplex C) (hS : S.ShortExact) :
    derivedSingleTriangle F S hS ∈ distTriang (DerivedCategory D) :=
  Functor.map_distinguished _ _ (boundedSingleTriangle_distinguished S hS)

instance rightDerived_preservesZeroMorphisms (n : ℕ) : (F.rightDerived n).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (totalOnInjectives_singleHomologyNatIso F n)

/-- Right derived functors take a short exact coefficient sequence to
an exact sequence at the middle object in each degree. -/
theorem rightDerived_exact_on_shortExact (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ) :
    (S.map (F.rightDerived n)).Exact := by
  let L := Plus.singleFunctor C 0 ⋙ totalOnInjectives F ⋙ Plus.homologyFunctor D (n : ℤ)
  have hL : (S.map L).Exact :=
    DerivedCategory.HomologySequence.exact₂ (derivedSingleTriangle F S hS)
      (derivedSingleTriangle_distinguished F S hS) (n : ℤ)
  exact ShortComplex.exact_of_iso (S.mapNatIso (totalOnInjectives_singleHomologyNatIso F n)) hL

/-- In a fixed right derived degree, the map of the last two objects
of a short exact sequence is an epimorphism if the next cohomology of
the first object vanishes. -/
theorem rightDerived_epi_on_shortExact (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)
    (hz : IsZero ((F.rightDerived (n + 1)).obj S.X₁)) :
    Epi ((F.rightDerived n).map S.g) := by
  let e := totalOnInjectives_singleHomologyNatIso F n
  let T₀ := derivedSingleTriangle F S hS
  have hd : T₀ ∈ distTriang (DerivedCategory D) := derivedSingleTriangle_distinguished F S hS
  have hm : IsZero ((H ((n : ℤ) + 1)).obj T₀.obj₁) := by
    change IsZero ((Plus.singleFunctor C 0 ⋙ totalOnInjectives F ⋙
      Plus.homologyFunctor D ((n : ℤ) + 1)).obj S.X₁)
    have hn : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by simp
    rw [← hn]
    exact hz.of_iso ((totalOnInjectives_singleHomologyNatIso F (n + 1)).app S.X₁)
  haveI : Epi ((H (n : ℤ)).map T₀.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T₀ hd (n : ℤ) ((n : ℤ) + 1)).mpr
      (hm.eq_of_tgt _ _)
  have he := e.hom.naturality S.g
  change (H (n : ℤ)).map T₀.mor₂ ≫ e.hom.app S.X₃ =
    e.hom.app S.X₂ ≫ (F.rightDerived n).map S.g at he
  haveI : Epi (e.hom.app S.X₂ ≫ (F.rightDerived n).map S.g) := by rw [← he]; infer_instance
  exact epi_of_epi (e.hom.app S.X₂) _

end ClassicalFPP.RightDerived
