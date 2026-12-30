import ClassicalFPP.SectionFourUnitaryCartanCoordinates
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace ClassicalFPP.SectionFour

/-- Reflection exchanges the two positions of each split pair and fixes
the unmatched middle position of an odd-dimensional block. -/
def unitarySplitReflection {p q : ℕ} {d : UnitaryBlockDatum p q}
    (e : Fin (p + q) ≃ d.SplitSlot) (i : Fin (p + q)) : Fin (p + q) :=
  e.symm ⟨(e i).1, (e i).2.rev⟩

theorem unitarySplitReflection_involutive {p q : ℕ} {d : UnitaryBlockDatum p q}
    (e : Fin (p + q) ≃ d.SplitSlot) : Function.Involutive (unitarySplitReflection e) := by
  intro i
  have he : e (e.symm ⟨(e i).1, (e i).2.rev⟩) = ⟨(e i).1, (e i).2.rev⟩ :=
    e.apply_symm_apply _
  simp only [unitarySplitReflection]
  rw [he]
  simp only [Fin.rev_rev]
  change e.symm (e i) = i
  exact e.symm_apply_apply i

private theorem unitaryBlock_row_sizes (b : UnitaryBlock) (hb : b.IsValid) :
    b.topSize = b.bottomSize ∨ b.topSize + 1 = b.bottomSize ∨ b.bottomSize + 1 = b.topSize := by
  have h := hb.2.1
  cases hs : b.shape <;> simp only [hs] at h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- Paired compact angular multiplicities add to two, including at the
fixed middle coordinate, whose multiplicity is one. -/
theorem unitarySplitCharacterMultiplicity_pair {p q : ℕ} {d : UnitaryBlockDatum p q}
    (hd : d.IsValid) (e : Fin (p + q) ≃ d.SplitSlot) (i : Fin (p + q)) :
    unitarySplitCharacterMultiplicity (e i) +
      unitarySplitCharacterMultiplicity (e (unitarySplitReflection e i)) = 2 := by
  have hb := unitaryBlock_row_sizes (d.block (e i).1) (hd.1 (e i).1)
  have hi := (e i).2.isLt
  have hr : (e i).2.rev.val =
      (d.block (e i).1).topSize + (d.block (e i).1).bottomSize - ((e i).2.val + 1) := rfl
  simp only [unitarySplitReflection, Equiv.apply_symm_apply]
  dsimp only [unitarySplitCharacterMultiplicity]
  split_ifs <;> omega

/-- A finite reflection-invariant family has the expected weighted
determinant product when complementary angular multiplicities add to two. -/
theorem weightedProduct_eq_product_pow {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → I) (hr : Function.Involutive r) (m : I → ℤ)
    (hm : ∀ i, m i + m (r i) = 2) (z : I → ℂ)
    (hz : ∀ i, z (r i) = z i) (hnz : ∀ i, z i ≠ 0) (a : ℤ) :
    (∏ i, z i ^ (m i * a)) = (∏ i, z i) ^ a := by
  have hs (i : I) : (m i - 1) * a + (m (r i) - 1) * a = 0 := by
    calc
      (m i - 1) * a + (m (r i) - 1) * a = (m i + m (r i) - 2) * a := by ring
      _ = 0 := by rw [hm]; ring
  have hc : (∏ i, z i ^ ((m i - 1) * a)) = 1 := by
    apply Finset.prod_ninvolution r
    · intro i
      rw [hz i, ← zpow_add₀ (hnz i), hs, zpow_zero]
    · intro i h hi
      have he := hm i
      rw [hi] at he
      have hm1 : m i = 1 := by omega
      exact h (by simp only [hm1, sub_self, zero_mul, zpow_zero])
    · intro i
      exact Finset.mem_univ _
    · exact hr
  calc
    (∏ i, z i ^ (m i * a)) = ∏ i, (z i ^ a * z i ^ ((m i - 1) * a)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_add₀ (hnz i)]
      congr 1
      ring
    _ = (∏ i, z i ^ a) * ∏ i, z i ^ ((m i - 1) * a) := Finset.prod_mul_distrib
    _ = (∏ i, z i) ^ a := by rw [hc, mul_one, Finset.prod_zpow]

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- The full angular character is the determinant power whenever the
actual split coordinates agree on each reflected pair. -/
theorem unitaryCompactTranslationCharacter_eq_det_of_reflection
    (Q : C.BlockInductionCoordinates d B D) (hd : d.IsValid) (a : ℤ) (k : D →ₐ[ℂ] ℂ)
    (hreflect : ∀ i, unitaryInducingCartanCoordinate Q k (unitarySplitReflection Q.order i) =
      unitaryInducingCartanCoordinate Q k i) :
    unitaryCompactTranslationCharacter Q a k =
      ((C.splitCompactMatrix Q.splitBasis).map
        (k.comp (Q.cartanRestriction.comp Q.restriction).toAlgHom)).det ^ a := by
  unfold unitaryCompactTranslationCharacter
  rw [weightedProduct_eq_product_pow (unitarySplitReflection Q.order)
    (unitarySplitReflection_involutive Q.order)
    (fun i ↦ unitarySplitCharacterMultiplicity (Q.order i))
    (unitarySplitCharacterMultiplicity_pair hd Q.order)
    (unitaryInducingCartanCoordinate Q k) hreflect
    (unitaryInducingCartanCoordinate_ne_zero C Q k) a]
  rw [unitaryInducingCartanMatrix_diagonal, Matrix.det_diagonal]

end ClassicalFPP.SectionFour
