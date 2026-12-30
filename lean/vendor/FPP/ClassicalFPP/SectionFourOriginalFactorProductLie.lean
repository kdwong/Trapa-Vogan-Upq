import ClassicalFPP.SectionFourOriginalFactorCartanCoordinates
import ClassicalFPP.SectionFourContentLeviProductLie

/-! The actual defining factor map and the original product inclusion. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr

/-- The chosen factor axes include in the original defining axes. -/
def contentLeviLeftLevelAxis (a : ℝ) (i : ContentLeviLevelAxes p (c₁) a) :
    ContentLeviLevelAxes n c a := ⟨e.symm (.inl i.val), i.property⟩

/-- The native defining matrix of a selected first-factor level is
exactly the corresponding matrix of the actual product inclusion. -/
theorem originalContentLeviFactorLie_product_left (a : ℝ) (ha : 0 < a)
    (Z : originalRotationLeviLie p (c₁) × originalRotationLeviLie q (c₂))
    (i k : ContentLeviLevelAxes p (c₁) a) :
    originalContentLeviFactorLie n c a ha (contentLeviProductLieJoin c e Z)
      (contentLeviLeftLevelAxis c e a i) (contentLeviLeftLevelAxis c e a k) =
    originalContentLeviFactorLie p (c₁) a ha Z.1 i k := by
  have hm := congrArg (compactLeviProductMatrixReindex e ℂ)
    (contentLeviProductLieJoin_matrix c e Z)
  rw [AlgEquiv.apply_symm_apply] at hm
  have h11 := congrArg (fun A ↦ A (.inl (.inl k.val)) (.inl (.inl i.val))) hm
  have h12 := congrArg (fun A ↦ A (.inl (.inl k.val)) (.inl (.inr i.val))) hm
  change contentLeviMatrix (contentLeviProductLieJoin c e Z)
    (.inl (e.symm (.inl k.val))) (.inl (e.symm (.inl i.val))) =
      contentLeviMatrix Z.1 (.inl k.val) (.inl i.val) at h11
  change contentLeviMatrix (contentLeviProductLieJoin c e Z)
    (.inl (e.symm (.inl k.val))) (.inr (e.symm (.inl i.val))) =
      contentLeviMatrix Z.1 (.inl k.val) (.inr i.val) at h12
  rw [originalContentLeviFactorLie_entry, originalContentLeviFactorLie_entry]
  change -contentLeviMatrix (contentLeviProductLieJoin c e Z)
      (.inl (e.symm (.inl k.val))) (.inl (e.symm (.inl i.val))) +
    Complex.I * ((c (e.symm (.inl i.val)) / a : ℝ) : ℂ) *
      contentLeviMatrix (contentLeviProductLieJoin c e Z)
        (.inl (e.symm (.inl k.val))) (.inr (e.symm (.inl i.val))) = _
  rw [h11, h12]
  rfl

end ClassicalFPP.SectionFour
