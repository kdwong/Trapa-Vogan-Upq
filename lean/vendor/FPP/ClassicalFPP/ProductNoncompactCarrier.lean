import ClassicalFPP.ProductAdjointAction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

private def submoduleProductEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (U : Submodule ℝ V) (Z : Submodule ℝ W) :
    U.prod Z ≃ₗ[ℝ] U × Z where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), ⟨x.1.property, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem complexified_product_submodule {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (U : Submodule ℝ V) (Z : Submodule ℝ W) :
    (U.prod Z).baseChange ℂ =
      ((U.baseChange ℂ).prod (Z.baseChange ℂ)).comap
        (TensorProduct.prodRight ℝ ℂ ℂ V W).toLinearMap := by
  let E := TensorProduct.prodRight ℝ ℂ ℂ V W
  let F := ((submoduleProductEquiv U Z).baseChange ℝ ℂ (U.prod Z) (U × Z)).trans
    (TensorProduct.prodRight ℝ ℂ ℂ U Z)
  let i := (U.prod Z).subtype.baseChange ℂ
  let j := (U.subtype.baseChange ℂ).prodMap (Z.subtype.baseChange ℂ)
  have hc : E.toLinearMap.comp i = j.comp F.toLinearMap :=
    TensorProduct.AlgebraTensorModule.ext (fun _ _ => rfl)
  ext z
  change (∃ t, i t = z) ↔
    (∃ u, U.subtype.baseChange ℂ u = (E z).1) ∧
      (∃ v, Z.subtype.baseChange ℂ v = (E z).2)
  constructor
  · rintro ⟨t, rfl⟩
    have ht := LinearMap.congr_fun hc t
    change E (i t) = j (F t) at ht
    exact ⟨⟨(F t).1, (congrArg Prod.fst ht).symm⟩,
      ⟨(F t).2, (congrArg Prod.snd ht).symm⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨F.symm (u, v), ?_⟩
    apply E.injective
    have ht := LinearMap.congr_fun hc (F.symm (u, v))
    change E (i (F.symm (u, v))) = j (F (F.symm (u, v))) at ht
    rw [F.apply_symm_apply] at ht
    exact ht.trans (Prod.ext hu hv)

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The noncompact subspace of the original product is the inverse image
of the product of the two factor noncompact subspaces. -/
theorem productNoncompactCarrier :
    (productCartanPair P Q).p = (P.p.prod Q.p).comap
      (productComplexificationLieEquiv g h).toLinearEquiv.toLinearMap := by
  change (Module.End.eigenspace (productCartanTheta P.theta Q.theta).toLinearMap (-1)).baseChange ℂ = _
  rw [productCartanTheta_eigenspace]
  exact complexified_product_submodule P.pReal Q.pReal

end ClassicalFPP
