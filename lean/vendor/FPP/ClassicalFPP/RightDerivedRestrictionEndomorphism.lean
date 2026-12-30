import ClassicalFPP.RightDerivedCoherence

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace ClassicalFPP.RightDerived

variable {C D C' D' : Type*}
  [Category C] [Abelian C] [Category D] [Abelian D]
  [Category C'] [Abelian C'] [Category D'] [Abelian D']
  [EnoughInjectives C] [EnoughInjectives C']
  {Γ : C ⥤ D} {Γ' : C' ⥤ D'} {A : D ⥤ D'} {B : C ⥤ C'}
  [Γ.Additive] [Γ'.Additive] [A.Additive] [B.Additive]
  [A.PreservesHomology] [B.PreservesHomology] [B.PreservesInjectiveObjects]

/-- Endomorphisms of the two exact functors are transported through the
derived comparison whenever they commute with the underived comparison. -/
theorem projectionIso_endomorphism_naturality (e : Γ ⋙ A ≅ B ⋙ Γ')
    (a : A ⟶ A) (b : B ⟶ B)
    (h : ∀ X, a.app (Γ.obj X) ≫ e.hom.app X = e.hom.app X ≫ Γ'.map (b.app X))
    (X : C) (n : ℕ) :
    a.app ((Γ.rightDerived n).obj X) ≫ (projectionIso Γ A B e n).hom.app X =
      (projectionIso Γ A B e n).hom.app X ≫ (Γ'.rightDerived n).map (b.app X) := by
  let I := InjectiveResolution.of X
  let J := mapInjectiveResolution B I
  let φ := (NatTrans.mapHomologicalComplex b (.up ℕ)).app I.cocomplex
  let H := HomologicalComplex.homologyMap ((Γ'.mapHomologicalComplex (.up ℕ)).map φ) n
  have hφ : J.ι.f 0 ≫ φ.f 0 = b.app X ≫ J.ι.f 0 := by
    rw [mapInjectiveResolution_coaugmentation_zero B I]
    exact b.naturality (show X ⟶ I.cocomplex.X 0 from I.ι.f 0)
  have hJ := InjectiveResolution.isoRightDerivedObj_inv_naturality (b.app X)
    J J φ hφ Γ' n
  let K := homologyComparisonIso I.cocomplex n (I.isoRightDerivedObj Γ n) e
  have hK : a.app ((Γ.rightDerived n).obj X) ≫ K.hom = K.hom ≫ H :=
    homologyComparisonIso_naturality I.cocomplex n (I.isoRightDerivedObj Γ n) e e
      a (Functor.whiskerRight b Γ') h
  rw [projectionIso_hom_app_eq e I n, projectionIsoObj_hom_factor e I n]
  have hhJ : H ≫ (J.isoRightDerivedObj Γ' n).inv =
      (J.isoRightDerivedObj Γ' n).inv ≫ (Γ'.rightDerived n).map (b.app X) := hJ.symm
  change a.app ((Γ.rightDerived n).obj X) ≫ (K.hom ≫ (J.isoRightDerivedObj Γ' n).inv) =
    (K.hom ≫ (J.isoRightDerivedObj Γ' n).inv) ≫ (Γ'.rightDerived n).map (b.app X)
  calc
    _ = (a.app ((Γ.rightDerived n).obj X) ≫ K.hom) ≫ (J.isoRightDerivedObj Γ' n).inv :=
      (Category.assoc _ _ _).symm
    _ = K.hom ≫ (H ≫ (J.isoRightDerivedObj Γ' n).inv) := by rw [hK, Category.assoc]
    _ = _ := by rw [hhJ, Category.assoc]

end ClassicalFPP.RightDerived
