import ClassicalFPP.SectionFourMatrixCartanReflection
import Mathlib.GroupTheory.Perm.Sign

/-! Permuting the shifted general linear row preserves the full
central character for the fixed standard upper triangular Borel. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- Half the sum of the standard upper triangular roots of gl(n). -/
def matrixStandardRho (n : ℕ) (i : Fin n) : ℂ := ((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2

/-- Evaluation of the actual Cartan projection at Λ−ρ for the standard
upper Borel, on the entire general linear enveloping center. -/
def matrixShiftedCartanCharacter (n : ℕ)
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n))
    (Λ : Fin n → ℂ) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] ℂ :=
  (matrixCartanEvaluation n (fun i ↦ Λ i - matrixStandardRho n i)).comp π

theorem matrixShiftedCartanCharacter_adjacent (n : ℕ) (a : Fin n)
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie (n + 1)))
    (hπ : IsMatrixLowerCartanProjection (n + 1) π) (Λ : Fin (n + 1) → ℂ) :
    matrixShiftedCartanCharacter (n + 1) π Λ =
      matrixShiftedCartanCharacter (n + 1) π (Λ ∘ Equiv.swap a.castSucc a.succ) := by
  let i := a.castSucc
  let j := a.succ
  let η : Fin (n + 1) → ℂ := fun k ↦ Λ k - matrixStandardRho (n + 1) k
  let η' : Fin (n + 1) → ℂ := fun k ↦ Λ (Equiv.swap i j k) - matrixStandardRho (n + 1) k
  let c : ℂ := 1 - (η j - η i)
  have hij : i ≠ j := a.castSucc_lt_succ.ne
  have hρ : matrixStandardRho (n + 1) i - matrixStandardRho (n + 1) j = 1 := by
    simp only [matrixStandardRho, i, j, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hrow : η' = fun k ↦ η k + c *
      ((Pi.single j (1 : ℂ) : Fin (n + 1) → ℂ) k -
        (Pi.single i (1 : ℂ) : Fin (n + 1) → ℂ) k) := by
    funext k
    by_cases hi : k = i
    · subst k
      simp only [η', Equiv.swap_apply_left, Pi.single_apply, hij, hij.symm, if_false,
        if_true, sub_zero, zero_sub]
      dsimp only [η, c]
      linear_combination -hρ
    · by_cases hj : k = j
      · subst k
        simp only [η', Equiv.swap_apply_right, Pi.single_apply, hij, hij.symm, if_false,
          if_true, sub_zero, zero_sub]
        dsimp only [η, c]
        linear_combination hρ
      · simp only [η', Equiv.swap_apply_of_ne_of_ne hi hj, Pi.single_apply, hi, hj,
          Ne.symm hi, Ne.symm hj, if_false, sub_self, mul_zero, add_zero]
        rfl
  let χ := matrixCartanLieCharacter (n + 1) η
  let ψ := matrixCartanLieCharacter (n + 1) η'
  have hH : χ (matrixCoroot (n + 1) j i) = η j - η i := by
    change (∑ k, η k * (matrixCoroot (n + 1) j i).val k k) = _
    simp [matrixCoroot, matrixDiagonalParameter, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib, Pi.single_apply, mul_ite]
  change (UniversalEnvelopingAlgebra.lift ℂ χ).comp π = (UniversalEnvelopingAlgebra.lift ℂ ψ).comp π
  apply matrixCartanEvaluation_affine_adjacent n a π hπ χ ψ
  intro T
  rw [hH]
  change (∑ k, η' k * T.val k k) = (∑ k, η k * T.val k k) + c * (T.val j j - T.val i i)
  rw [hrow]
  simp only [add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [Pi.single_apply, ite_mul, mul_ite]

/-- The fixed standard-Borel character depends only on the shifted row
up to permutation. Scalar central directions and common translations
are retained exactly. -/
theorem matrixShiftedCartanCharacter_permutation (n : ℕ)
    (π : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (matrixDiagonalLie n))
    (hπ : IsMatrixLowerCartanProjection n π) (Λ : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    matrixShiftedCartanCharacter n π Λ = matrixShiftedCartanCharacter n π (Λ ∘ σ) := by
  cases n with
  | zero =>
    have he : Λ ∘ σ = Λ := funext (fun i ↦ Fin.elim0 i)
    rw [he]
  | succ n =>
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {σ | ∀ Λ : Fin (n + 1) → ℂ,
          matrixShiftedCartanCharacter (n + 1) π Λ =
            matrixShiftedCartanCharacter (n + 1) π (Λ ∘ σ)}
        one_mem' := fun Λ ↦ rfl
        mul_mem' := by
          intro τ σ hτ hσ Λ
          exact (hτ Λ).trans (hσ (Λ ∘ τ)) }
    have hs : Set.range (fun a : Fin n ↦ Equiv.swap a.castSucc a.succ) ⊆ S := by
      rintro _ ⟨a, rfl⟩ Λ
      exact matrixShiftedCartanCharacter_adjacent n a π hπ Λ
    have hclosure := Submonoid.closure_le.mpr hs
    have hσ : σ ∈ S := hclosure (by rw [Equiv.Perm.mclosure_swap_castSucc_succ n]; trivial)
    exact hσ Λ

end ClassicalFPP.SectionFour
