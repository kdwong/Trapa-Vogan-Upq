import AlgebraicFPP.UnitaryWeightHeight
import AlgebraicFPP.UnitaryCompactTangent
import AlgebraicFPP.UnitaryCompactDifferential
import SharedGK.Modules.Structure

/-! Matrix units and highest vectors for the two compact rows. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates

variable {p q : ℕ}
local notation "I" => Fin (p+q)
local notation "a₁" => (fun i : Fin p ↦ (finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q)))
local notation "a₂" => (fun j : Fin q ↦ (finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q)))
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation]
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)

abbrev compactMatrixMap : K →ₗ⁅ℂ⁆ UnitaryMatrixLie p q :=
  C.lie.toLieHom.comp P.inclusion

theorem compactMatrixMap_injective : Function.Injective C.compactMatrixMap :=
  fun _ _ h ↦ R.injective (C.lie.injective h)

theorem compactMatrixMap_range (Z : UnitaryMatrixLie p q) :
    (∃ X, C.compactMatrixMap X = Z) ↔ Z ∈ UnitarySection.compact (UnitarySection.row p q) := by
  rw [compact_iff]
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨_,_,C.inclusion X⟩
  rintro ⟨U,V,rfl⟩
  exact compact_tangent C U V

/-- A simultaneous eigenvector for the compact diagonal, killed
by all the strict upper triangular units in either definite row. -/
theorem highest_units (hc : C.HasStandardCompactTypes)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral) :
    let τ := F.compactType μ hμ
    letI := τ.action
    let ρ := RationalComodule.lieAction (B := ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ)
    ∃ v, v ≠ 0 ∧
      (∀ X (d : (I) → ℂ), C.compactMatrixMap X = diagonal d →
        ρ X v = (∑ i, μ.matrixEntry i * d i) • v) ∧
      ∀ X i j, i < j → C.compactMatrixMap X = single i j 1 → ρ X v = 0 := by
  obtain ⟨v,hv,hd,he⟩ := C.compact_highest hc μ hμ
  refine ⟨v,hv,?_,?_⟩
  · intro X d hx
    change C.lie (P.inclusion X) = diagonal d at hx
    have h := hd X (fun i j hij ↦ by
      dsimp only; rw [hx,diagonal_apply_ne _ (fun e ↦ hij (by simpa using e))])
      (fun i j hij ↦ by dsimp only; rw [hx,diagonal_apply_ne _ (fun e ↦ hij (by simpa using e))])
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin p ⊕ Fin q ≃ (I)),Fintype.sum_sum_type]
    simp only [hx,diagonal_apply_eq,Complex.ofReal_zero,sub_zero] at h
    simpa only [UnitaryWeight.matrixEntry,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
      using! h
  intro X i j hij hx
  change C.lie (P.inclusion X) = single i j 1 at hx
  apply he X
  · intro a b hab
    dsimp only; rw [hx]
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    simp only [finSumFinEquiv_apply_left] at hij
    change a < b at hij
    exact hab (by omega)
  intro a b hab
  dsimp only; rw [hx]
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl,rfl⟩
  simp only [finSumFinEquiv_apply_right] at hij
  rw [Fin.natAdd_lt_natAdd_iff] at hij
  exact hab (by omega)

end UnitaryMatrixCoordinates

end ClassicalFPP
