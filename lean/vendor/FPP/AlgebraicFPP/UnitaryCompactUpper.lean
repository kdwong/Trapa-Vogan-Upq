import AlgebraicFPP.Symplectic.SplitGramInvolution

/-! The compact part of an upper triangular split block. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP
open Matrix
namespace UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)
  (o : Fin (p+q) ≃ d.SplitSlot)
local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
local notation "G" => d.splitGram o

/-- The signed reflection in the split basis is an involution. -/
theorem splitGram_square : G * G = 1 := by
  apply Matrix.ext
  intro i j
  have he := d.splitGram_sandwich o 1 i j
  rw [mul_one] at he
  by_cases h : i = j
  · subst j
    rw [he,one_apply_eq,mul_one,splitGram_pair,one_apply_eq]
  rw [he,one_apply_ne (fun h' ↦ h ((d.mirror_involutive o).injective h')),
    mul_zero,zero_mul,one_apply_ne h]

theorem mirror_same_block (i : I) : (o (d.mirror o i)).1 = (o i).1 := by
  rw [order_mirror]
  rfl

theorem order_eq_of_block_position (i j : I) (h : (o i).1 = (o j).1)
    (he : (o i).2.val = (o j).2.val) : i = j := by
  apply o.injective
  generalize o i = a, o j = b at *
  rcases a with ⟨k,a⟩
  rcases b with ⟨l,b⟩
  change k = l at h
  subst l
  exact congrArg (fun a ↦ (⟨k,a⟩ : d.SplitSlot)) (Fin.ext he)

/-- A compact upper triangular element of the block Levi is diagonal. -/
theorem compact_upper_diagonal (X : M)
    (hb : ∀ i j, (o i).1 ≠ (o j).1 → X i j = 0)
    (hu : ∀ i j, (o j).2.val < (o i).2.val → X i j = 0)
    (hc : G * X * G = X) : X = diagonal (diag X) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq,diag_apply]
  rw [diagonal_apply_ne _ h]
  by_cases hk : (o i).1 = (o j).1
  · rcases lt_trichotomy (o i).2.val (o j).2.val with hlt|he|hgt
    · have hr := d.mirror_lt o j i hk.symm hlt
      rw [← hc,splitGram_sandwich,hu _ _ hr,mul_zero,zero_mul]
    · exact (h (d.order_eq_of_block_position o i j hk he)).elim
    exact hu i j hgt
  exact hb i j hk

end UnitaryBlockDatum

end ClassicalFPP
