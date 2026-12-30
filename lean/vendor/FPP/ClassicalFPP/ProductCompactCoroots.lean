import ClassicalFPP.ProductCompactRho
import ClassicalFPP.RationalFirstLevel

noncomputable section

open LieAlgebra
open scoped TensorProduct

namespace ClassicalFPP

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

private def compactLeft : P.k →ₗ⁅ℂ⁆ (productCartanPair P Q).k :=
  (productCompactLieEquiv P Q).symm.toLieHom.comp (LieHom.inl ℂ P.k Q.k)

private def compactRight : Q.k →ₗ⁅ℂ⁆ (productCartanPair P Q).k :=
  (productCompactLieEquiv P Q).symm.toLieHom.comp (LieHom.inr ℂ P.k Q.k)

private theorem left_weight_neg (μ : Module.Dual ℂ D₁.h) :
    productCompactWeightEquiv P Q D₁.h D₂.h (-μ, 0) =
      -productCompactWeightEquiv P Q D₁.h D₂.h (μ, 0) :=
  map_neg ((productCompactWeightEquiv P Q D₁.h D₂.h).toLinearMap.comp
    (LinearMap.inl ℂ (Module.Dual ℂ D₁.h) (Module.Dual ℂ D₂.h))) μ

private theorem right_weight_neg (μ : Module.Dual ℂ D₂.h) :
    productCompactWeightEquiv P Q D₁.h D₂.h (0, -μ) =
      -productCompactWeightEquiv P Q D₁.h D₂.h (0, μ) :=
  map_neg ((productCompactWeightEquiv P Q D₁.h D₂.h).toLinearMap.comp
    (LinearMap.inr ℂ (Module.Dual ℂ D₁.h) (Module.Dual ℂ D₂.h))) μ

private theorem left_root_mem (μ : Module.Dual ℂ D₁.h) {x : P.k}
    (hx : x ∈ rootSpace D₁.h μ) :
    compactLeft (P := P) (Q := Q) x ∈ rootSpace (productCompactCartan P Q D₁.h D₂.h)
      (productCompactWeightEquiv P Q D₁.h D₂.h (μ, 0)) := by
  apply (mem_productCompactRootSpace_iff P Q D₁.h D₂.h μ 0 _).mpr
  have he := (productCompactLieEquiv P Q).apply_symm_apply (x, 0)
  change productCompactLieEquiv P Q (compactLeft (P := P) (Q := Q) x) = (x, 0) at he
  rw [he]
  exact ⟨⟨hx, fun h => False.elim (h rfl)⟩, ⟨zero_mem _, fun _ => rfl⟩⟩

private theorem right_root_mem (μ : Module.Dual ℂ D₂.h) {x : Q.k}
    (hx : x ∈ rootSpace D₂.h μ) :
    compactRight (P := P) (Q := Q) x ∈ rootSpace (productCompactCartan P Q D₁.h D₂.h)
      (productCompactWeightEquiv P Q D₁.h D₂.h (0, μ)) := by
  apply (mem_productCompactRootSpace_iff P Q D₁.h D₂.h 0 μ _).mpr
  have he := (productCompactLieEquiv P Q).apply_symm_apply (0, x)
  change productCompactLieEquiv P Q (compactRight (P := P) (Q := Q) x) = (0, x) at he
  rw [he]
  exact ⟨⟨zero_mem _, fun _ => rfl⟩, ⟨hx, fun h => False.elim (h rfl)⟩⟩

private theorem cartan_symm_val (x : D₁.h) (y : D₂.h) :
    productCompactLieEquiv P Q
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (x, y)).val = (x.val, y.val) := by
  have he := productCompactCartanEquiv_apply P Q D₁.h D₂.h
    ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (x, y))
  rw [LieEquiv.apply_symm_apply] at he
  exact he.symm

private theorem left_cartan (x : D₁.h) :
    compactLeft (P := P) (Q := Q) x.val =
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (x, 0)).val := by
  apply (productCompactLieEquiv P Q).injective
  change productCompactLieEquiv P Q ((productCompactLieEquiv P Q).symm (x.val, 0)) = _
  rw [LieEquiv.apply_symm_apply]
  exact (cartan_symm_val D₁ D₂ x 0).symm

private theorem right_cartan (x : D₂.h) :
    compactRight (P := P) (Q := Q) x.val =
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (0, x)).val := by
  apply (productCompactLieEquiv P Q).injective
  change productCompactLieEquiv P Q ((productCompactLieEquiv P Q).symm (0, x.val)) = _
  rw [LieEquiv.apply_symm_apply]
  exact (cartan_symm_val D₁ D₂ 0 x).symm

/-- The specified positive elements on the original product compact Cartan. -/
def productCompactPositiveElement : productCompactCartan P Q D₁.h D₂.h :=
  (productCompactCartanEquiv P Q D₁.h D₂.h).symm (D₁.positiveElement, D₂.positiveElement)

/-- Coroots of the original product are the zero-extended factor coroots. -/
def productCompactCoroot (γ : (productCompactCartan P Q D₁.h D₂.h).root) :
    productCompactCartan P Q D₁.h D₂.h :=
  match (productCompactRootEquiv P Q D₁.h D₂.h).symm γ with
  | .inl α => (productCompactCartanEquiv P Q D₁.h D₂.h).symm (D₁.coroot α, 0)
  | .inr β => (productCompactCartanEquiv P Q D₁.h D₂.h).symm (0, D₂.coroot β)

theorem productCompactCoroot_inl (α : D₁.h.root) :
    productCompactCoroot D₁ D₂ (productCompactRootEquiv P Q D₁.h D₂.h (.inl α)) =
      (productCompactCartanEquiv P Q D₁.h D₂.h).symm (D₁.coroot α, 0) := by
  unfold productCompactCoroot
  rw [Equiv.symm_apply_apply]

theorem productCompactCoroot_inr (β : D₂.h.root) :
    productCompactCoroot D₁ D₂ (productCompactRootEquiv P Q D₁.h D₂.h (.inr β)) =
      (productCompactCartanEquiv P Q D₁.h D₂.h).symm (0, D₂.coroot β) := by
  unfold productCompactCoroot
  rw [Equiv.symm_apply_apply]

private theorem root_inl_apply (α : D₁.h.root) (z : productCompactCartan P Q D₁.h D₂.h) :
    (productCompactRootEquiv P Q D₁.h D₂.h (.inl α)).val z =
      α.val (productCompactCartanEquiv P Q D₁.h D₂.h z).1 := by
  have he := LinearMap.congr_fun (productCompactRootEquiv_inl_toLinear P Q D₁.h D₂.h α) z
  change _ = α.val (productCompactCartanEquiv P Q D₁.h D₂.h z).1 + 0 at he
  exact he.trans (add_zero _)

private theorem root_inr_apply (β : D₂.h.root) (z : productCompactCartan P Q D₁.h D₂.h) :
    (productCompactRootEquiv P Q D₁.h D₂.h (.inr β)).val z =
      β.val (productCompactCartanEquiv P Q D₁.h D₂.h z).2 := by
  have he := LinearMap.congr_fun (productCompactRootEquiv_inr_toLinear P Q D₁.h D₂.h β) z
  change _ = 0 + β.val (productCompactCartanEquiv P Q D₁.h D₂.h z).2 at he
  exact he.trans (zero_add _)

theorem productCompactPositiveElement_regular
    (γ : (productCompactCartan P Q D₁.h D₂.h).root) :
    (γ.val (productCompactPositiveElement D₁ D₂)).re ≠ 0 := by
  obtain ⟨r, rfl⟩ := (productCompactRootEquiv P Q D₁.h D₂.h).surjective γ
  cases r with
  | inl α =>
    rw [root_inl_apply]
    change (α.val ((productCompactCartanEquiv P Q D₁.h D₂.h)
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm
        (D₁.positiveElement, D₂.positiveElement))).1).re ≠ 0
    rw [LieEquiv.apply_symm_apply]
    exact D₁.regular α
  | inr β =>
    rw [root_inr_apply]
    change (β.val ((productCompactCartanEquiv P Q D₁.h D₂.h)
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm
        (D₁.positiveElement, D₂.positiveElement))).2).re ≠ 0
    rw [LieEquiv.apply_symm_apply]
    exact D₂.regular β

theorem productCompactCoroot_normalized
    (γ : (productCompactCartan P Q D₁.h D₂.h).root) :
    γ.val (productCompactCoroot D₁ D₂ γ) = 2 := by
  obtain ⟨r, rfl⟩ := (productCompactRootEquiv P Q D₁.h D₂.h).surjective γ
  cases r with
  | inl α =>
    rw [productCompactCoroot_inl, root_inl_apply, LieEquiv.apply_symm_apply]
    exact D₁.coroot_normalized α
  | inr β =>
    rw [productCompactCoroot_inr, root_inr_apply, LieEquiv.apply_symm_apply]
    exact D₂.coroot_normalized β

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem left_bracket (α : D₁.h.root) :
    ∃ (x : rootSpace (productCompactCartan P Q D₁.h D₂.h)
        (productCompactRootEquiv P Q D₁.h D₂.h (.inl α)).val)
      (y : rootSpace (productCompactCartan P Q D₁.h D₂.h)
        (fun z => -(productCompactRootEquiv P Q D₁.h D₂.h (.inl α)).val z)),
      ⁅x.val, y.val⁆ =
        (productCompactCoroot D₁ D₂ (productCompactRootEquiv P Q D₁.h D₂.h (.inl α))).val := by
  obtain ⟨x, y, hxy⟩ := D₁.coroot_bracket α
  have hx := left_root_mem D₁ D₂ α.val.toLinear (x := x.val) x.property
  have hy := left_root_mem D₁ D₂ (-α.val.toLinear) (x := y.val) y.property
  rw [left_weight_neg] at hy
  refine ⟨⟨compactLeft (P := P) (Q := Q) x.val, ?_⟩,
    ⟨compactLeft (P := P) (Q := Q) y.val, ?_⟩, ?_⟩
  · change _ ∈ rootSpace _ (productCompactRootEquiv P Q D₁.h D₂.h (.inl α)).val.toLinear
    rw [productCompactRootEquiv_inl_toLinear]
    exact hx
  · change _ ∈ rootSpace _ (-(productCompactRootEquiv P Q D₁.h D₂.h (.inl α)).val.toLinear)
    rw [productCompactRootEquiv_inl_toLinear]
    exact hy
  · have hc := congrArg (fun z : productCompactCartan P Q D₁.h D₂.h => z.val)
      (productCompactCoroot_inl D₁ D₂ α)
    have hb := (compactLeft (P := P) (Q := Q)).map_lie x.val y.val
    have hb := hb.symm.trans (congrArg (compactLeft (P := P) (Q := Q)) hxy)
    have hb := hb.trans (left_cartan D₁ D₂ (D₁.coroot α))
    exact hb.trans hc.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem right_bracket (β : D₂.h.root) :
    ∃ (x : rootSpace (productCompactCartan P Q D₁.h D₂.h)
        (productCompactRootEquiv P Q D₁.h D₂.h (.inr β)).val)
      (y : rootSpace (productCompactCartan P Q D₁.h D₂.h)
        (fun z => -(productCompactRootEquiv P Q D₁.h D₂.h (.inr β)).val z)),
      ⁅x.val, y.val⁆ =
        (productCompactCoroot D₁ D₂ (productCompactRootEquiv P Q D₁.h D₂.h (.inr β))).val := by
  obtain ⟨x, y, hxy⟩ := D₂.coroot_bracket β
  have hx := right_root_mem D₁ D₂ β.val.toLinear (x := x.val) x.property
  have hy := right_root_mem D₁ D₂ (-β.val.toLinear) (x := y.val) y.property
  rw [right_weight_neg] at hy
  refine ⟨⟨compactRight (P := P) (Q := Q) x.val, ?_⟩,
    ⟨compactRight (P := P) (Q := Q) y.val, ?_⟩, ?_⟩
  · change _ ∈ rootSpace _ (productCompactRootEquiv P Q D₁.h D₂.h (.inr β)).val.toLinear
    rw [productCompactRootEquiv_inr_toLinear]
    exact hx
  · change _ ∈ rootSpace _ (-(productCompactRootEquiv P Q D₁.h D₂.h (.inr β)).val.toLinear)
    rw [productCompactRootEquiv_inr_toLinear]
    exact hy
  · have hc := congrArg (fun z : productCompactCartan P Q D₁.h D₂.h => z.val)
      (productCompactCoroot_inr D₁ D₂ β)
    have hb := (compactRight (P := P) (Q := Q)).map_lie x.val y.val
    have hb := hb.symm.trans (congrArg (compactRight (P := P) (Q := Q)) hxy)
    have hb := hb.trans (right_cartan D₁ D₂ (D₂.coroot β))
    exact hb.trans hc.symm

/-- The original product coroots have the required opposite-root bracket witnesses. -/
theorem productCompactCoroot_bracket
    (γ : (productCompactCartan P Q D₁.h D₂.h).root) :
    ∃ (x : rootSpace (productCompactCartan P Q D₁.h D₂.h) γ.val)
      (y : rootSpace (productCompactCartan P Q D₁.h D₂.h) (fun z => -γ.val z)),
      ⁅x.val, y.val⁆ = (productCompactCoroot D₁ D₂ γ).val := by
  obtain ⟨r, rfl⟩ := (productCompactRootEquiv P Q D₁.h D₂.h).surjective γ
  cases r with
  | inl α => exact left_bracket D₁ D₂ α
  | inr β => exact right_bracket D₁ D₂ β

end ClassicalFPP
