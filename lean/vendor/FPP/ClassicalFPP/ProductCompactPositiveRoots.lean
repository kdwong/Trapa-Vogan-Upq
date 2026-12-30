import ClassicalFPP.ProductCompactWeightData

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

private theorem positive_le_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H] (H₀ : H) (S : Submodule ℂ L) :
    (positiveRootSubalgebra H H₀).toSubmodule ≤ S ↔
      ∀ χ : Module.Dual ℂ H, 0 < (χ H₀).re → (rootSpace H χ).toSubmodule ≤ S := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, iSup_le_iff]

private theorem root_le_positive {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H] (H₀ : H)
    (χ : Module.Dual ℂ H) (hχ : 0 < (χ H₀).re) :
    (rootSpace H χ).toSubmodule ≤ (positiveRootSubalgebra H H₀).toSubmodule :=
  (positive_le_iff H H₀ _).mp le_rfl χ hχ

theorem positiveRootSubalgebra_parts {L L₁ L₂ : Type*}
    [LieRing L] [LieAlgebra ℂ L] [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂]
    (T : LieSubalgebra ℂ L) (H : LieSubalgebra ℂ L₁) (J : LieSubalgebra ℂ L₂)
    [LieRing.IsNilpotent T] [LieRing.IsNilpotent H] [LieRing.IsNilpotent J]
    (E : L ≃ₗ[ℂ] L₁ × L₂)
    (W : (Module.Dual ℂ H × Module.Dual ℂ J) ≃ₗ[ℂ] Module.Dual ℂ T)
    (T₀ : T) (H₀ : H) (J₀ : J)
    (he : ∀ α β, W (α, β) T₀ = α H₀ + β J₀)
    (hr : ∀ α β x, x ∈ rootSpace T (W (α, β)) ↔
      ((E x).1 ∈ rootSpace H α ∧ (β ≠ 0 → (E x).1 = 0)) ∧
      ((E x).2 ∈ rootSpace J β ∧ (α ≠ 0 → (E x).2 = 0))) :
    (positiveRootSubalgebra T T₀).toSubmodule =
      ((positiveRootSubalgebra H H₀).toSubmodule.prod
        (positiveRootSubalgebra J J₀).toSubmodule).comap E.toLinearMap := by
  let N := (positiveRootSubalgebra T T₀).toSubmodule
  let N₁ := (positiveRootSubalgebra H H₀).toSubmodule
  let N₂ := (positiveRootSubalgebra J J₀).toSubmodule
  apply le_antisymm
  · apply (positive_le_iff T T₀ _).mpr
    intro χ hχ x hx
    obtain ⟨⟨α, β⟩, rfl⟩ := W.surjective χ
    have hp := (hr α β x).mp hx
    rw [he] at hχ
    change (E x).1 ∈ N₁ ∧ (E x).2 ∈ N₂
    constructor
    · by_cases hb : β = 0
      · exact root_le_positive H H₀ α (by simpa [hb] using hχ) hp.1.1
      · rw [hp.1.2 hb]
        exact N₁.zero_mem
    · by_cases ha : α = 0
      · exact root_le_positive J J₀ β (by simpa [ha] using hχ) hp.2.1
      · rw [hp.2.2 ha]
        exact N₂.zero_mem
  · have h₁ : N₁ ≤ N.comap
        (E.symm.toLinearMap.comp (LinearMap.inl ℂ L₁ L₂)) := by
      apply (positive_le_iff H H₀ _).mpr
      intro α ha y hy
      change E.symm (y, 0) ∈ N
      apply root_le_positive T T₀ (W (α, 0))
        (by simpa only [he, LinearMap.zero_apply, zero_add, add_zero] using ha)
      apply (hr α 0 _).mpr
      rw [E.apply_symm_apply]
      exact ⟨⟨hy, fun hz => False.elim (hz rfl)⟩, ⟨zero_mem _, fun _ => rfl⟩⟩
    have h₂ : N₂ ≤ N.comap
        (E.symm.toLinearMap.comp (LinearMap.inr ℂ L₁ L₂)) := by
      apply (positive_le_iff J J₀ _).mpr
      intro β hb y hy
      change E.symm (0, y) ∈ N
      apply root_le_positive T T₀ (W (0, β))
        (by simpa only [he, LinearMap.zero_apply, zero_add, add_zero] using hb)
      apply (hr 0 β _).mpr
      rw [E.apply_symm_apply]
      exact ⟨⟨zero_mem _, fun _ => rfl⟩, ⟨hy, fun hz => False.elim (hz rfl)⟩⟩
    intro x hx
    change (E x).1 ∈ N₁ ∧ (E x).2 ∈ N₂ at hx
    have hs : E.symm ((E x).1, 0) + E.symm (0, (E x).2) = x := by
      rw [← map_add]
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using E.symm_apply_apply x
    exact hs ▸ N.add_mem (h₁ hx.1) (h₂ hx.2)

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
  (H : LieSubalgebra ℂ P.k) (J : LieSubalgebra ℂ Q.k)
  [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The positive compact root subalgebra of the original product is the
inverse image of the product of the two factor positive root subalgebras. -/
theorem productCompactPositiveRootSubalgebra (H₀ : H) (J₀ : J) :
    (positiveRootSubalgebra (productCompactCartan P Q H J)
      ((productCompactCartanEquiv P Q H J).symm (H₀, J₀))).toSubmodule =
      ((positiveRootSubalgebra H H₀).toSubmodule.prod
        (positiveRootSubalgebra J J₀).toSubmodule).comap
          (productCompactLieEquiv P Q).toLinearEquiv.toLinearMap := by
  let F := productCompactCartanEquiv P Q H J
  let W := productCompactWeightEquiv P Q H J
  have he (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) :
      W (α, β) (F.symm (H₀, J₀)) = α H₀ + β J₀ := by
    change α (F (F.symm (H₀, J₀))).1 + β (F (F.symm (H₀, J₀))).2 = _
    rw [F.apply_symm_apply]
  exact positiveRootSubalgebra_parts _ H J (productCompactLieEquiv P Q).toLinearEquiv W
    (F.symm (H₀, J₀)) H₀ J₀ he (mem_productCompactRootSpace_iff P Q H J)

end ClassicalFPP
