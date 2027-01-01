import ClassicalFPP.RightDerivedShortExact

/-! # Injectivity in a fixed derived degree -/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open ClassicalFPP.RightDerived

namespace Upq.Aq.Pf
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

open private ClassicalFPP.RightDerived.derivedSingleTriangle
  ClassicalFPP.RightDerived.derivedSingleTriangle_distinguished from ClassicalFPP.RightDerivedShortExact in
set_option backward.isDefEq.respectTransparency false in
theorem derived_mono (F : C ⥤ D) [F.Additive] (S : ShortComplex C)
    (hS : S.ShortExact) (n : ℕ)
    (hz : ∀ j : ℕ, j + 1 = n → IsZero ((F.rightDerived j).obj S.X₃)) :
    Mono ((F.rightDerived n).map S.f) := by
  let e := totalOnInjectives_singleHomologyNatIso F n
  let T := ClassicalFPP.RightDerived.derivedSingleTriangle F S hS
  have hd : T ∈ distTriang (DerivedCategory D) :=
    ClassicalFPP.RightDerived.derivedSingleTriangle_distinguished F S hS
  let H := DerivedCategory.homologyFunctor D
  have hm : IsZero ((H ((n:ℤ) - 1)).obj T.obj₃) := by
    cases n with
    | zero => exact totalOnInjectives_singleHomology_isZero_of_neg F S.X₃ (-1) (by decide)
    | succ n =>
      rw [show ((n.succ:ℕ):ℤ) - 1 = (n:ℤ) by omega]
      exact (hz n rfl).of_iso ((totalOnInjectives_singleHomologyNatIso F n).app S.X₃)
  have : Mono ((H (n:ℤ)).map T.mor₁) :=
    (HomologySequence.mono_homologyMap_mor₁_iff T hd ((n:ℤ)-1) (n:ℤ)).mpr (hm.eq_of_src _ _)
  have he := e.hom.naturality S.f
  change (H (n:ℤ)).map T.mor₁ ≫ e.hom.app S.X₂ =
    e.hom.app S.X₁ ≫ (F.rightDerived n).map S.f at he
  have he' : (F.rightDerived n).map S.f =
      e.inv.app S.X₁ ≫ (H (n:ℤ)).map T.mor₁ ≫ e.hom.app S.X₂ := by
    rw [he,← Category.assoc,e.inv_hom_id_app,Category.id_comp]
  rw [he']
  infer_instance

end Upq.Aq.Pf
end
