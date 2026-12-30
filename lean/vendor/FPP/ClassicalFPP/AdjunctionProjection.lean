import SharedGK.Modules.Basic
import Mathlib.CategoryTheory.Adjunction.Unique

noncomputable section

open CategoryTheory

namespace ClassicalFPP

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {R : D ⥤ C} {F : C ⥤ D} (a : R ⊣ F)
  {T A : D ⥤ D} {S B : C ⥤ C} (d : T ⊣ A) (c : S ⊣ B)
  (e : T ⋙ R ≅ R ⋙ S)

local notation "p" => Adjunction.ofNatIsoLeft (d.comp a) e
local notation "q" => a.comp c

/-- The projection isomorphism carries the transpose of a natural evaluation
map to the functorial image of its restricted transpose. -/
theorem rightAdjointProjection_transpose (μ : T ⟶ 𝟭 D) (ν : S ⟶ 𝟭 C)
    (h : ∀ X, e.hom.app X ≫ ν.app (R.obj X) = R.map (μ.app X)) (Y : C) :
    d.homEquiv (F.obj Y) (F.obj Y) (μ.app (F.obj Y)) ≫
      ((p).rightAdjointUniq q).hom.app Y = F.map (c.homEquiv Y Y (ν.app Y)) := by
  let X := F.obj Y
  let f := d.homEquiv X X (μ.app X)
  let g := c.homEquiv Y Y (ν.app Y)
  change f ≫ ((p).rightAdjointUniq q).hom.app Y = F.map g
  apply (((q).homEquiv X Y).symm).injective
  have hl : ((q).homEquiv X Y).symm (f ≫ ((p).rightAdjointUniq q).hom.app Y) =
      ((p).homEquiv X Y).symm f := by
    rw [(q).homEquiv_naturality_left_symm]
    have he := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (p) (q) Y
    exact (congrArg (fun k : (R ⋙ S).obj (A.obj X) ⟶ Y ↦ (R ⋙ S).map f ≫ k)
      he).trans ((p).homEquiv_counit X Y f).symm
  have hid : (a.homEquiv X Y).symm (𝟙 X) = a.counit.app Y := a.homEquiv_symm_id Y
  have ht : (a.homEquiv X (B.obj Y)).symm (F.map g) = a.counit.app Y ≫ g := by
    exact ((congrArg (a.homEquiv X (B.obj Y)).symm (Category.id_comp (F.map g))).symm.trans
      (a.homEquiv_naturality_right_symm (𝟙 X) g)).trans (congrArg (fun k ↦ k ≫ g) hid)
  rw [hl, Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv]
  simp only [Equiv.symm_trans_apply]
  have hf : (d.homEquiv X X).symm f = μ.app X := Equiv.symm_apply_apply _ _
  have hg : (c.homEquiv Y Y).symm g = ν.app Y := Equiv.symm_apply_apply _ _
  rw [hf, ht, c.homEquiv_naturality_left_symm]
  change _ = S.map (a.counit.app Y) ≫ (c.homEquiv Y Y).symm g
  rw [hg, Adjunction.homEquiv_counit, ← h X]
  have hk : e.inv.app X ≫ e.hom.app X ≫ ν.app (R.obj X) = ν.app (R.obj X) :=
    (e.app X).inv_hom_id_assoc _
  exact (Category.assoc (e.inv.app X) (e.hom.app X ≫ ν.app (R.obj X))
    (a.counit.app Y)).symm.trans
      ((congrArg (fun k : (R ⋙ S).obj X ⟶ R.obj X ↦ k ≫ a.counit.app Y) hk).trans
        (ν.naturality (a.counit.app Y)).symm)

section LeftAdjoint

variable {C₀ D₀ : Type*} [Category* C₀] [Category* D₀]
  {L : C₀ ⥤ D₀} {R₀ : D₀ ⥤ C₀} (a₀ : L ⊣ R₀)
  {T₀ A₀ : D₀ ⥤ D₀} {S₀ B₀ : C₀ ⥤ C₀} (d₀ : T₀ ⊣ A₀) (c₀ : S₀ ⊣ B₀)
  (e₀ : A₀ ⋙ R₀ ≅ R₀ ⋙ B₀)

local notation "p₀" => Adjunction.ofNatIsoRight (a₀.comp d₀) e₀
local notation "q₀" => c₀.comp a₀

set_option backward.isDefEq.respectTransparency false in
/-- A left adjoint carries evaluation to evaluation under the projection
isomorphism when its right adjoint carries the transposed evaluations to each other. -/
theorem leftAdjointProjection_evaluation (μ : T₀ ⟶ 𝟭 D₀) (ν : S₀ ⟶ 𝟭 C₀)
    (h : ∀ X, R₀.map (d₀.homEquiv X X (μ.app X)) ≫ e₀.hom.app X =
      c₀.homEquiv (R₀.obj X) (R₀.obj X) (ν.app (R₀.obj X))) (Y : C₀) :
    ((p₀).leftAdjointUniq (q₀)).hom.app Y ≫ L.map (ν.app Y) = μ.app (L.obj Y) := by
  let u : Y ⟶ R₀.obj (L.obj Y) := a₀.unit.app Y
  let f : T₀.obj (L.obj Y) ⟶ L.obj Y := μ.app (L.obj Y)
  let g : S₀.obj Y ⟶ Y := ν.app Y
  apply ((p₀).homEquiv Y (L.obj Y)).injective
  have hl : (p₀).homEquiv Y (L.obj Y) (((p₀).leftAdjointUniq (q₀)).hom.app Y ≫ L.map g) =
      (q₀).homEquiv Y (L.obj Y) (L.map g) := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.homEquiv_unit]
  have hp : (p₀).homEquiv Y (L.obj Y) f =
      u ≫ R₀.map (d₀.homEquiv (L.obj Y) (L.obj Y) f) ≫ e₀.hom.app (L.obj Y) := by
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    change a₀.homEquiv Y _ (d₀.homEquiv _ _ f) ≫ _ = _
    rw [Adjunction.homEquiv_unit, Category.assoc]
  have hq : (q₀).homEquiv Y (L.obj Y) (L.map g) =
      c₀.homEquiv Y Y g ≫ B₀.map u := by
    rw [Adjunction.comp_homEquiv]
    change c₀.homEquiv Y _ (a₀.homEquiv (S₀.obj Y) (L.obj Y) (L.map g)) = _
    have hg : a₀.homEquiv (S₀.obj Y) (L.obj Y) (L.map g) = g ≫ u :=
      (a₀.homEquiv_unit _ _ _).trans (a₀.unit.naturality g).symm
    exact (congrArg (c₀.homEquiv Y (R₀.obj (L.obj Y))) hg).trans
      (c₀.homEquiv_naturality_right g u)
  have hn : c₀.homEquiv Y Y g ≫ B₀.map u =
      u ≫ c₀.homEquiv (R₀.obj (L.obj Y)) (R₀.obj (L.obj Y)) (ν.app (R₀.obj (L.obj Y))) := by
    exact (c₀.homEquiv_naturality_right g u).symm.trans
      ((congrArg (c₀.homEquiv Y (R₀.obj (L.obj Y))) (ν.naturality u).symm).trans
        (c₀.homEquiv_naturality_left u (ν.app (R₀.obj (L.obj Y)))))
  exact hl.trans (hq.trans (hn.trans ((congrArg (u ≫ ·) (h (L.obj Y))).symm.trans hp.symm)))

end LeftAdjoint

end ClassicalFPP
