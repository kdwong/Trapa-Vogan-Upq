import ClassicalFPP.SectionTenCenter

/-! Additivity of algebraic right derived induction. -/
noncomputable section
open CategoryTheory
namespace ClassicalFPP.SectionTen
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] [EnoughInjectives C]

set_option backward.isDefEq.respectTransparency false in
/-- A sum of lifts is a lift of the sum. -/
theorem derived_additive (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive where
  map_add {X Y} f g := by
    let I := InjectiveResolution.of X
    let J := InjectiveResolution.of Y
    let a := InjectiveResolution.desc f J I
    let b := InjectiveResolution.desc g J I
    have ha : I.ι ≫ a = (CochainComplex.single₀ C).map f ≫ J.ι :=
      InjectiveResolution.desc_commutes f J I
    have hb : I.ι ≫ b = (CochainComplex.single₀ C).map g ≫ J.ι :=
      InjectiveResolution.desc_commutes g J I
    have hab : I.ι ≫ (a+b) = (CochainComplex.single₀ C).map (f+g) ≫ J.ι := by
      rw [Preadditive.comp_add, ha, hb, CategoryTheory.Functor.map_add, Preadditive.add_comp]
    rw [F.rightDerived_map_eq n _ (a+b) hab, F.rightDerived_map_eq n f a ha,
      F.rightDerived_map_eq n g b hb, CategoryTheory.Functor.map_add,
      Preadditive.add_comp, Preadditive.comp_add]

end ClassicalFPP.SectionTen
