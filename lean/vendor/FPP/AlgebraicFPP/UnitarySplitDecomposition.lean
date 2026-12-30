import AlgebraicFPP.UnitaryCompactUpper

/-! The sum of the Borel and compact Lie algebras in split coordinates. -/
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

/-- Decompose a block diagonal matrix as the sum of a block upper
triangular matrix and a fixed point of the compact involution. -/
theorem split_triangular_compact (X : M)
    (hb : ∀ i j, (o i).1 ≠ (o j).1 → X i j = 0) :
    ∃ Y : M, G * Y * G = Y ∧
      (∀ i j, (o i).1 ≠ (o j).1 → Y i j = 0) ∧
      ∀ i j, (o j).2.val < (o i).2.val → (X - Y) i j = 0 := by
  let L : M := fun i j ↦ if (o j).2.val < (o i).2.val then X i j else 0
  have hl (i j : I) (h : (o i).1 ≠ (o j).1) : L i j = 0 := by simp [L,hb i j h]
  have hr (i j : I) (h : (o i).1 ≠ (o j).1) :
      (G * L * G) i j = 0 := by
    have he : (o (d.mirror o i)).1 ≠ (o (d.mirror o j)).1 := by
      rwa [mirror_same_block,mirror_same_block]
    rw [splitGram_sandwich,hl _ _ he,mul_zero,zero_mul]
  refine ⟨L + G * L * G,?_,?_,?_⟩
  · rw [mul_add,add_mul,← mul_assoc (G) ((G) * L),← mul_assoc (G) (G),
      splitGram_square,one_mul,mul_assoc L,splitGram_square,mul_one]
    exact add_comm _ _
  · intro i j h
    rw [Matrix.add_apply,hl _ _ h,hr _ _ h,add_zero]
  intro i j h
  have h₀ : (G * L * G) i j = 0 := by
    by_cases hk : (o i).1 = (o j).1
    · have hm : L (d.mirror o i) (d.mirror o j) = 0 :=
        if_neg (not_lt_of_ge (d.mirror_lt o i j hk h).le)
      rw [splitGram_sandwich,hm,mul_zero,zero_mul]
    exact hr i j hk
  rw [Matrix.sub_apply,Matrix.add_apply,h₀,add_zero,show L i j = X i j from if_pos h,sub_self]

end UnitaryBlockDatum

end ClassicalFPP
