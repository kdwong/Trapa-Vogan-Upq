import ClassicalFPP.ProductCompactCoroots
import Mathlib.LinearAlgebra.BilinearForm.Hom

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

private def weightedForm {U V Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (E : Z ≃ₗ[ℝ] U × V) (B : LinearMap.BilinForm ℝ U) (C : LinearMap.BilinForm ℝ V)
    (a b : ℝ) : LinearMap.BilinForm ℝ Z :=
  (a • B).comp ((LinearMap.fst ℝ U V).comp E.toLinearMap)
    ((LinearMap.fst ℝ U V).comp E.toLinearMap) +
  (b • C).comp ((LinearMap.snd ℝ U V).comp E.toLinearMap)
    ((LinearMap.snd ℝ U V).comp E.toLinearMap)

private theorem form_nonnegative {U : Type*} [AddCommGroup U] [Module ℝ U]
    (B : LinearMap.BilinForm ℝ U) (hB : ∀ x, x ≠ 0 → 0 < B x x) (x : U) :
    0 ≤ B x x := by
  by_cases hx : x = 0
  · subst x
    simp only [LinearMap.BilinForm.zero_left, le_refl]
  · exact (hB x hx).le

private theorem weightedForm_positive {U V Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (E : Z ≃ₗ[ℝ] U × V) (B : LinearMap.BilinForm ℝ U) (C : LinearMap.BilinForm ℝ V)
    (hB : ∀ x, x ≠ 0 → 0 < B x x) (hC : ∀ x, x ≠ 0 → 0 < C x x)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Z) (hx : x ≠ 0) :
    0 < weightedForm E B C a b x x := by
  change 0 < a * B (E x).1 (E x).1 + b * C (E x).2 (E x).2
  have he : E x ≠ 0 := fun hz => hx (E.injective (hz.trans E.map_zero.symm))
  by_cases h₁ : (E x).1 = 0
  · have h₂ : (E x).2 ≠ 0 := fun hz => he (Prod.ext h₁ hz)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg ha.le (form_nonnegative B hB _)) (mul_pos hb (hC _ h₂))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos ha (hB _ h₁)) (mul_nonneg hb.le (form_nonnegative C hC _))

private theorem weightedForm_symmetric {U V Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Z] [Module ℝ Z]
    (E : Z ≃ₗ[ℝ] U × V) (B : LinearMap.BilinForm ℝ U) (C : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) (hC : C.IsSymm) (a b : ℝ) :
    (weightedForm E B C a b).IsSymm := by
  refine ⟨fun x y => ?_⟩
  change a * B (E x).1 (E y).1 + b * C (E x).2 (E y).2 =
    a * B (E y).1 (E x).1 + b * C (E y).2 (E x).2
  rw [hB.eq (E x).1 (E y).1, hC.eq (E x).2 (E y).2]

private theorem reflection_left {U V Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (W : (U × V) ≃ₗ[ℂ] Z) (μ : U × V) (α : U) (c : ℂ) :
    W μ - c • W (α, 0) = W (μ.1 - c • α, μ.2) := by
  rw [← map_smul, ← map_sub]
  apply congrArg W
  apply Prod.ext
  · rfl
  · change μ.2 - c • (0 : V) = μ.2
    rw [smul_zero, sub_zero]

private theorem reflection_right {U V Z : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (W : (U × V) ≃ₗ[ℂ] Z) (μ : U × V) (β : V) (c : ℂ) :
    W μ - c • W (0, β) = W (μ.1, μ.2 - c • β) := by
  rw [← map_smul, ← map_sub]
  apply congrArg W
  apply Prod.ext
  · change μ.1 - c • (0 : U) = μ.1
    rw [smul_zero, sub_zero]
  · rfl

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  {P : CartanPair A₁ g} {Q : CartanPair A₂ h}
  (D₁ : CompactWeightData P) (D₂ : CompactWeightData Q)

/-- The positive weighted orthogonal form on the original product Cartan dual. -/
def productCompactWeightForm (a b : ℝ) :
    LinearMap.BilinForm ℝ (Module.Dual ℂ (productCompactCartan P Q D₁.h D₂.h)) :=
  weightedForm ((productCompactWeightEquiv P Q D₁.h D₂.h).symm.restrictScalars ℝ)
    D₁.weightForm D₂.weightForm a b

theorem productCompactWeightForm_apply (a b : ℝ)
    (μ ν : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h) :
    productCompactWeightForm D₁ D₂ a b
      (productCompactWeightEquiv P Q D₁.h D₂.h μ)
      (productCompactWeightEquiv P Q D₁.h D₂.h ν) =
      a * D₁.weightForm μ.1 ν.1 + b * D₂.weightForm μ.2 ν.2 := by
  change a * D₁.weightForm
      ((productCompactWeightEquiv P Q D₁.h D₂.h).symm
        (productCompactWeightEquiv P Q D₁.h D₂.h μ)).1
      ((productCompactWeightEquiv P Q D₁.h D₂.h).symm
        (productCompactWeightEquiv P Q D₁.h D₂.h ν)).1 +
    b * D₂.weightForm
      ((productCompactWeightEquiv P Q D₁.h D₂.h).symm
        (productCompactWeightEquiv P Q D₁.h D₂.h μ)).2
      ((productCompactWeightEquiv P Q D₁.h D₂.h).symm
        (productCompactWeightEquiv P Q D₁.h D₂.h ν)).2 = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem productCompactWeightForm_symmetric (a b : ℝ) :
    (productCompactWeightForm D₁ D₂ a b).IsSymm :=
  weightedForm_symmetric _ _ _ D₁.symmetric D₂.symmetric a b

theorem productCompactWeightForm_positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (μ : Module.Dual ℂ (productCompactCartan P Q D₁.h D₂.h)) (hμ : μ ≠ 0) :
    0 < productCompactWeightForm D₁ D₂ a b μ μ :=
  weightedForm_positive _ _ _ D₁.positive D₂.positive ha hb μ hμ

private theorem weight_cartan_left (μ : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h)
    (x : D₁.h) :
    productCompactWeightEquiv P Q D₁.h D₂.h μ
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (x, 0)) = μ.1 x := by
  rcases μ with ⟨μ, ν⟩
  change μ ((productCompactCartanEquiv P Q D₁.h D₂.h)
    ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (x, 0))).1 +
    ν ((productCompactCartanEquiv P Q D₁.h D₂.h)
    ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (x, 0))).2 = _
  rw [LieEquiv.apply_symm_apply, map_zero, add_zero]

private theorem weight_cartan_right (μ : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h)
    (x : D₂.h) :
    productCompactWeightEquiv P Q D₁.h D₂.h μ
      ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (0, x)) = μ.2 x := by
  rcases μ with ⟨μ, ν⟩
  change μ ((productCompactCartanEquiv P Q D₁.h D₂.h)
    ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (0, x))).1 +
    ν ((productCompactCartanEquiv P Q D₁.h D₂.h)
    ((productCompactCartanEquiv P Q D₁.h D₂.h).symm (0, x))).2 = _
  rw [LieEquiv.apply_symm_apply, map_zero, zero_add]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem productCompactReflection_inl (α : D₁.h.root)
    (μ : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h) :
    productCompactWeightEquiv P Q D₁.h D₂.h μ -
      (productCompactWeightEquiv P Q D₁.h D₂.h μ)
        (productCompactCoroot D₁ D₂ (productCompactRootEquiv P Q D₁.h D₂.h (.inl α))) •
        (productCompactRootEquiv P Q D₁.h D₂.h (.inl α)).val.toLinear =
    productCompactWeightEquiv P Q D₁.h D₂.h
      (μ.1 - μ.1 (D₁.coroot α) • α.val.toLinear, μ.2) := by
  let W := productCompactWeightEquiv P Q D₁.h D₂.h
  have hc := congrArg (fun z : productCompactCartan P Q D₁.h D₂.h => W μ z)
    (productCompactCoroot_inl D₁ D₂ α)
  have hc := hc.trans (weight_cartan_left D₁ D₂ μ (D₁.coroot α))
  have hr := productCompactRootEquiv_inl_toLinear P Q D₁.h D₂.h α
  exact (congrArg₂ (fun (c : ℂ) (η : Module.Dual ℂ (productCompactCartan P Q D₁.h D₂.h)) =>
    W μ - c • η) hc hr).trans (reflection_left W μ α.val.toLinear (μ.1 (D₁.coroot α)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem productCompactReflection_inr (β : D₂.h.root)
    (μ : Module.Dual ℂ D₁.h × Module.Dual ℂ D₂.h) :
    productCompactWeightEquiv P Q D₁.h D₂.h μ -
      (productCompactWeightEquiv P Q D₁.h D₂.h μ)
        (productCompactCoroot D₁ D₂ (productCompactRootEquiv P Q D₁.h D₂.h (.inr β))) •
        (productCompactRootEquiv P Q D₁.h D₂.h (.inr β)).val.toLinear =
    productCompactWeightEquiv P Q D₁.h D₂.h
      (μ.1, μ.2 - μ.2 (D₂.coroot β) • β.val.toLinear) := by
  let W := productCompactWeightEquiv P Q D₁.h D₂.h
  have hc := congrArg (fun z : productCompactCartan P Q D₁.h D₂.h => W μ z)
    (productCompactCoroot_inr D₁ D₂ β)
  have hc := hc.trans (weight_cartan_right D₁ D₂ μ (D₂.coroot β))
  have hr := productCompactRootEquiv_inr_toLinear P Q D₁.h D₂.h β
  exact (congrArg₂ (fun (c : ℂ) (η : Module.Dual ℂ (productCompactCartan P Q D₁.h D₂.h)) =>
    W μ - c • η) hc hr).trans (reflection_right W μ β.val.toLinear (μ.2 (D₂.coroot β)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original product weight form is invariant under all compact root reflections. -/
theorem productCompactWeightForm_reflection (a b : ℝ)
    (γ : (productCompactCartan P Q D₁.h D₂.h).root)
    (μ ν : Module.Dual ℂ (productCompactCartan P Q D₁.h D₂.h)) :
    productCompactWeightForm D₁ D₂ a b
      (μ - μ (productCompactCoroot D₁ D₂ γ) • γ.val.toLinear)
      (ν - ν (productCompactCoroot D₁ D₂ γ) • γ.val.toLinear) =
      productCompactWeightForm D₁ D₂ a b μ ν := by
  let W := productCompactWeightEquiv P Q D₁.h D₂.h
  let B := productCompactWeightForm D₁ D₂ a b
  obtain ⟨μ, rfl⟩ := W.surjective μ
  obtain ⟨ν, rfl⟩ := W.surjective ν
  change B (W μ - W μ (productCompactCoroot D₁ D₂ γ) • γ.val.toLinear)
    (W ν - W ν (productCompactCoroot D₁ D₂ γ) • γ.val.toLinear) = B (W μ) (W ν)
  have hB₀ := productCompactWeightForm_apply D₁ D₂ a b μ ν
  obtain ⟨r, rfl⟩ := (productCompactRootEquiv P Q D₁.h D₂.h).surjective γ
  cases r with
  | inl α =>
    have hm := productCompactReflection_inl D₁ D₂ α μ
    have hn := productCompactReflection_inl D₁ D₂ α ν
    have hB := congrArg₂ (fun x y => B x y) hm hn
    have hB₁ := productCompactWeightForm_apply D₁ D₂ a b
      (μ.1 - μ.1 (D₁.coroot α) • α.val.toLinear, μ.2)
      (ν.1 - ν.1 (D₁.coroot α) • α.val.toLinear, ν.2)
    have hi := congrArg (fun t : ℝ => a * t + b * D₂.weightForm μ.2 ν.2)
      (D₁.reflection_invariant α μ.1 ν.1)
    exact hB.trans (hB₁.trans (hi.trans hB₀.symm))
  | inr β =>
    have hm := productCompactReflection_inr D₁ D₂ β μ
    have hn := productCompactReflection_inr D₁ D₂ β ν
    have hB := congrArg₂ (fun x y => B x y) hm hn
    have hB₁ := productCompactWeightForm_apply D₁ D₂ a b
      (μ.1, μ.2 - μ.2 (D₂.coroot β) • β.val.toLinear)
      (ν.1, ν.2 - ν.2 (D₂.coroot β) • β.val.toLinear)
    have hi := congrArg (fun t : ℝ => a * D₁.weightForm μ.1 ν.1 + b * t)
      (D₂.reflection_invariant β μ.2 ν.2)
    exact hB.trans (hB₁.trans (hi.trans hB₀.symm))

end ClassicalFPP
