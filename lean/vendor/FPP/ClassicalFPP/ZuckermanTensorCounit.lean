import ClassicalFPP.ZuckermanTensorReciprocity
import ClassicalFPP.PairFiniteDualRestriction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

section Tensor

variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates C g} [P.Presentation] (hC : AlgebraicPointsSeparate C)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

/-- The counit of the finite-tensor adjunction is evaluation. -/
theorem tensorDualCounit_tmul (Y : Representations.{u} P) (y : Y.V)
    (f : Module.Dual ℂ T.V) (t : T.V) :
    linearMap ((tensorDualAdjunction hC T).counit.app Y) ((y ⊗ₜ[ℂ] f) ⊗ₜ[ℂ] t) =
      f t • y := by
  rw [← Adjunction.homEquiv_symm_id, tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact tensorDualEval_tmul hC T Y y f t

end Tensor

/-- The transposition formula for the counit of a commuting square of adjunctions. -/
private theorem transpose_counit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} {F G : C ⥤ C} {F' G' : D ⥤ D}
    (a : L ⊣ R) (b : F ⊣ G) (c : F' ⊣ G')
    (e : F ⋙ L ≅ L ⋙ F') (d : G ⋙ L ≅ L ⋙ G') (p : R ⋙ G ≅ G' ⋙ R)
    (h : ∀ X Y (f : F.obj X ⟶ R.obj Y),
      (a.homEquiv X (G'.obj Y)).symm (b.homEquiv X (R.obj Y) f ≫ p.hom.app Y) =
      c.homEquiv (L.obj X) Y (e.inv.app X ≫ (a.homEquiv (F.obj X) Y).symm f))
    (k : ∀ X Y (g : L.obj X ⟶ Y),
      c.homEquiv (L.obj (G.obj X)) Y (e.inv.app (G.obj X) ≫ L.map (b.counit.app X) ≫ g) =
        d.hom.app X ≫ G'.map g)
    (Y : D) :
    L.map (p.hom.app Y) ≫ a.counit.app (G'.obj Y) =
      d.hom.app (R.obj Y) ≫ G'.map (a.counit.app Y) := by
  let W := G.obj (R.obj Y)
  let f := (b.homEquiv W (R.obj Y)).symm (𝟙 W)
  have t := h W Y f
  have hf : b.homEquiv W (R.obj Y) f = 𝟙 W := (b.homEquiv W (R.obj Y)).apply_symm_apply _
  have hf' : f = b.counit.app (R.obj Y) := Adjunction.homEquiv_symm_id _ _
  rw [hf, Category.id_comp, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, hf'] at t
  exact t.trans (k (R.obj Y) Y (a.counit.app Y))

section Restriction

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "T₀" => restrictCompact r T
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "F₀" => tensorRight (T₀) hB
local notation "a" => restrictCompactZuckermanAdjunction r hP
local notation "b" => tensorDualAdjunction hC T
local notation "c" => tensorDualAdjunction hB (T₀)
local notation "p" => zuckermanTensorDualIso r hC hB T hP
local notation "d" => restrictCompactTensorDualIso r hC hB T
local notation "e" => restrictCompactTensorIso r hC hB T

local instance zuckermanTensorCounitRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

set_option maxHeartbeats 570000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restriction_tensor_transpose (X : Representations.{u} P) (Y : Representations.{u} Q)
    (g₁ : (Res).obj X ⟶ Y) :
    ((c).homEquiv ((Res).obj ((G).obj X)) Y)
        ((e).inv.app ((G).obj X) ≫ (Res).map ((b).counit.app X) ≫ g₁) =
      (d).hom.app X ≫ (G₀).map g₁ := by
  let W := (G).obj X
  apply ((c).homEquiv ((Res).obj W) Y).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  let D := (Res).obj (tensorProduct W T hC)
  have he (z : (tensorProduct W T hC).V) : linearMap ((e).inv.app W) z = z := by
    have h := congrArg (fun m : D ⟶ D ↦ linearMap m z) ((e).app W).hom_inv_id
    change linearMap ((e).inv.app W) z = z at h
    exact h
  apply hom_ext
  apply TensorProduct.ext'
  intro z t
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | tmul y φ =>
    rw [linearMap_comp, LinearMap.comp_apply]
    erw [he ((y ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] t)]
    change linearMap g₁
        (linearMap ((b).counit.app X) ((y ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] t)) =
      linearMap ((c).counit.app Y)
        ((linearMap g₁ y ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] t)
    let l : X.V →ₗ[ℂ] Y.V := linearMap g₁
    let ψ : Module.Dual ℂ T.V := φ
    exact (congrArg l (tensorDualCounit_tmul hC T X y ψ t)).trans
      ((l.map_smul (ψ t) y).trans (tensorDualCounit_tmul hB (T₀) Y (l y) ψ t).symm)
  | add z z' hz hz' =>
    simp only [TensorProduct.add_tmul, map_add, hz, hz']

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Zuckerman tensor projection is adjoint to the Zuckerman counit
tensored with the restricted contragredient. -/
theorem zuckermanTensorDualIso_counit (Y : Representations.{u} Q) :
    (Res).map ((p).hom.app Y) ≫ (a).counit.app ((G₀).obj Y) =
      (d).hom.app ((Γ).obj Y) ≫ (G₀).map ((a).counit.app Y) := by
  exact transpose_counit (a) (b) (c) (e) (d) (p)
    (zuckermanTensorDualIso_reciprocity r hC hB T hP)
    (restriction_tensor_transpose r hC hB T) Y

end Restriction

end ClassicalFPP.Representations
