import ClassicalFPP.SectionFourMatrixBorel
import ClassicalFPP.SectionSixExtremalRestriction

/-! Matrix Lie subalgebras specified by permitted matrix entries. -/

noncomputable section
open Matrix

set_option autoImplicit false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Matrices supported on a transitive relation, with the commutator bracket. -/
def matrixSupportedLie (r : I → I → Prop) (hr : ∀ ⦃i j k⦄, r i j → r j k → r i k) :
    LieSubalgebra ℂ (Matrix I I ℂ) where
  carrier := {X | ∀ i j, ¬ r i j → X i j = 0}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' hX hY := fun i j h ↦ by simp [hX i j h, hY i j h]
  smul_mem' a _ hX := fun i j h ↦ by simp [hX i j h]
  lie_mem' {X Y} hX hY := by
    classical
    intro i j h
    change (X * Y - Y * X) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hterm (Z T : Matrix I I ℂ) (hZ : ∀ i j, ¬ r i j → Z i j = 0)
        (hT : ∀ i j, ¬ r i j → T i j = 0) (k : I) :
        Z i k * T k j = 0 := by
      by_cases hz : r i k
      · rw [hT k j (fun ht ↦ h (hr hz ht)), mul_zero]
      · rw [hZ i k hz, zero_mul]
    simp only [hterm X Y hX hY, hterm Y X hY hX, Finset.sum_const_zero, sub_zero]

theorem matrixSupportedLie_single (r : I → I → Prop) (hr : ∀ ⦃i j k⦄, r i j → r j k → r i k)
    (i j : I) (h : r i j) (a : ℂ) :
    Matrix.single i j a ∈ matrixSupportedLie r hr := by
  intro u v huv
  by_cases hu : i = u <;> by_cases hv : j = v
  · subst u
    subst v
    exact (huv h).elim
  all_goals simp [hu, hv]

variable {J : Type*} (block : I → J) (ord : I → ℕ)

/-- The matrix Lie algebra preserving every block. -/
def matrixBlockLie : LieSubalgebra ℂ (Matrix I I ℂ) :=
  matrixSupportedLie (fun i j ↦ block i = block j) (by
    intro i j k h h'
    exact h.trans h')

/-- The strictly lower-triangular part of each block. -/
def matrixBlockLower : LieSubalgebra ℂ (matrixBlockLie block) :=
  (matrixSupportedLie (fun i j ↦ block i = block j ∧ ord j < ord i)
    (by
      intro i j k h h'
      exact ⟨h.1.trans h'.1, h'.2.trans h.2⟩)).comap (matrixBlockLie block).incl

/-- The upper-triangular part of each block, including its diagonal. -/
def matrixBlockUpper : LieSubalgebra ℂ (matrixBlockLie block) :=
  (matrixSupportedLie (fun i j ↦ block i = block j ∧ ord i ≤ ord j)
    (by
      intro i j k h h'
      exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩)).comap (matrixBlockLie block).incl

/-- Splitting each block into its strict lower and upper parts gives
the full block matrix Lie algebra. -/
theorem matrixBlockLower_sup_upper :
    (matrixBlockLower block ord).toSubmodule ⊔ (matrixBlockUpper block ord).toSubmodule = ⊤ := by
  classical
  apply top_unique
  intro X _
  let L₀ : Matrix I I ℂ := fun i j ↦ if ord j < ord i then X.val i j else 0
  let U₀ : Matrix I I ℂ := fun i j ↦ if ord i ≤ ord j then X.val i j else 0
  let L : matrixBlockLie block := ⟨L₀, fun i j h ↦ by simp [L₀, X.property i j h]⟩
  let U : matrixBlockLie block := ⟨U₀, fun i j h ↦ by simp [U₀, X.property i j h]⟩
  apply Submodule.mem_sup.mpr
  refine ⟨L, ?_, U, ?_, ?_⟩
  · intro i j hij
    by_cases hb : block i = block j
    · exact if_neg (fun h ↦ hij ⟨hb, h⟩)
    · change L₀ i j = 0
      simp [L₀, X.property i j hb]
  · intro i j hij
    by_cases hb : block i = block j
    · exact if_neg (fun h ↦ hij ⟨hb, h⟩)
    · change U₀ i j = 0
      simp [U₀, X.property i j hb]
  · apply Subtype.ext
    ext i j
    change L₀ i j + U₀ i j = X.val i j
    by_cases h : ord j < ord i
    · simp [L₀, U₀, h, not_le.mpr h]
    · simp [L₀, U₀, h, le_of_not_gt h]

end ClassicalFPP
