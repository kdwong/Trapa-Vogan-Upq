import ClassicalFPP.ProductCompactRootSpaces

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace ClassicalFPP

def rootOfLinear {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (χ : Module.Dual ℂ H) (hχ : rootSpace H χ ≠ ⊥) (h0 : χ ≠ 0) : H.root := by
  classical
  refine ⟨⟨χ, hχ⟩, ?_⟩
  simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hz
  apply h0
  ext z
  exact congr_fun hz z

theorem root_linear_ne_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] (α : H.root) :
    α.val.toLinear ≠ 0 := by
  intro he
  exact (H.isNonZero_coe_root α) (Weight.coe_toLinear_eq_zero_iff.mp he)

theorem root_ext_linear {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] {α β : H.root}
    (he : α.val.toLinear = β.val.toLinear) : α = β := by
  apply Subtype.ext
  apply Weight.ext
  intro z
  exact LinearMap.congr_fun he z

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
  (H : LieSubalgebra ℂ P.k) (J : LieSubalgebra ℂ Q.k)
  [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]

/-- The two factor root systems map into the roots of the original product compact Cartan. -/
def productCompactRootMap (r : H.root ⊕ J.root) : (productCompactCartan P Q H J).root := by
  let W := productCompactWeightEquiv P Q H J
  cases r with
  | inl α =>
    refine rootOfLinear _ (W (α.val.toLinear, 0)) ?_ ?_
    · exact (productCompactRootSpace_ne_bot_iff P Q H J _ _).mpr
        (Or.inl ⟨α.val.genWeightSpace_ne_bot, rfl⟩)
    · intro he
      have hp := W.injective (he.trans W.map_zero.symm)
      exact root_linear_ne_zero H α (congrArg Prod.fst hp)
  | inr β =>
    refine rootOfLinear _ (W (0, β.val.toLinear)) ?_ ?_
    · exact (productCompactRootSpace_ne_bot_iff P Q H J _ _).mpr
        (Or.inr ⟨β.val.genWeightSpace_ne_bot, rfl⟩)
    · intro he
      have hp := W.injective (he.trans W.map_zero.symm)
      exact root_linear_ne_zero J β (congrArg Prod.snd hp)

theorem productCompactRootMap_inl_toLinear (α : H.root) :
    (productCompactRootMap P Q H J (.inl α)).val.toLinear =
      productCompactWeightEquiv P Q H J (α.val.toLinear, 0) := by
  ext z
  rfl

theorem productCompactRootMap_inr_toLinear (β : J.root) :
    (productCompactRootMap P Q H J (.inr β)).val.toLinear =
      productCompactWeightEquiv P Q H J (0, β.val.toLinear) := by
  ext z
  rfl

/-- Every nonzero compact root of the original product comes from exactly one factor. -/
def productCompactRootEquiv : (H.root ⊕ J.root) ≃ (productCompactCartan P Q H J).root := by
  let W := productCompactWeightEquiv P Q H J
  apply Equiv.ofBijective (productCompactRootMap P Q H J)
  constructor
  · intro a b hab
    have he := congrArg (fun r : (productCompactCartan P Q H J).root => r.val.toLinear) hab
    cases a with
    | inl α =>
      cases b with
      | inl β =>
        simp only [productCompactRootMap_inl_toLinear] at he
        exact congrArg Sum.inl (root_ext_linear H (congrArg Prod.fst (W.injective he)))
      | inr β =>
        simp only [productCompactRootMap_inl_toLinear, productCompactRootMap_inr_toLinear] at he
        exact False.elim (root_linear_ne_zero H α (congrArg Prod.fst (W.injective he)))
    | inr α =>
      cases b with
      | inl β =>
        simp only [productCompactRootMap_inl_toLinear, productCompactRootMap_inr_toLinear] at he
        exact False.elim (root_linear_ne_zero J α (congrArg Prod.snd (W.injective he)))
      | inr β =>
        simp only [productCompactRootMap_inr_toLinear] at he
        exact congrArg Sum.inr (root_ext_linear J (congrArg Prod.snd (W.injective he)))
  · intro γ
    obtain ⟨⟨α, β⟩, he⟩ := W.surjective γ.val.toLinear
    have hroot : rootSpace (productCompactCartan P Q H J) (W (α, β)) ≠ ⊥ := by
      rw [he]
      exact γ.val.genWeightSpace_ne_bot
    rcases (productCompactRootSpace_ne_bot_iff P Q H J α β).mp hroot with
      ⟨hα, hβ⟩ | ⟨hβ, hα⟩
    · have hα0 : α ≠ 0 := by
        intro hz
        apply root_linear_ne_zero _ γ
        rw [← he, hz, hβ]
        change W (0 : Module.Dual ℂ H × Module.Dual ℂ J) = 0
        exact W.map_zero
      refine ⟨.inl (rootOfLinear H α hα hα0), ?_⟩
      apply root_ext_linear
      rw [productCompactRootMap_inl_toLinear]
      change W (α, 0) = γ.val.toLinear
      simpa only [hβ] using he
    · have hβ0 : β ≠ 0 := by
        intro hz
        apply root_linear_ne_zero _ γ
        rw [← he, hz, hα]
        change W (0 : Module.Dual ℂ H × Module.Dual ℂ J) = 0
        exact W.map_zero
      refine ⟨.inr (rootOfLinear J β hβ hβ0), ?_⟩
      apply root_ext_linear
      rw [productCompactRootMap_inr_toLinear]
      change W (0, β) = γ.val.toLinear
      simpa only [hα] using he

theorem productCompactRootEquiv_inl_toLinear (α : H.root) :
    (productCompactRootEquiv P Q H J (.inl α)).val.toLinear =
      productCompactWeightEquiv P Q H J (α.val.toLinear, 0) :=
  productCompactRootMap_inl_toLinear P Q H J α

theorem productCompactRootEquiv_inr_toLinear (β : J.root) :
    (productCompactRootEquiv P Q H J (.inr β)).val.toLinear =
      productCompactWeightEquiv P Q H J (0, β.val.toLinear) :=
  productCompactRootMap_inr_toLinear P Q H J β

end ClassicalFPP
