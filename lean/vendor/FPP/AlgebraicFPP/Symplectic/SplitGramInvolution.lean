import ClassicalFPP.SectionFourUnitaryCartanDeterminant
import ClassicalFPP.SectionSixUnitarySplitTorus
import AlgebraicFPP.Symplectic.UnitaryMirror

/-! The Hermitian form of a split basis is a signed permutation matrix. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryBlockDatum
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

open private ClassicalFPP.SectionFour.unitarySplitGram_reflected_entry
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

variable (o : Fin (p+q) ≃ d.SplitSlot)
local notation "G" => d.splitGram o

theorem splitGram_off (i j : Fin (p+q)) (h : j ≠ d.mirror o i) : G i j = 0 :=
  SectionSix.unitarySplitGram_reflection_support o i j h

theorem splitGram_pair (i : Fin (p+q)) :
    G i (d.mirror o i) * G (d.mirror o i) i = 1 := by
  by_cases h : d.mirror o i = i
  · have hv := congrArg (fun j ↦ (o j).2.val) h
    rw [order_mirror] at hv
    change (o i).2.rev.val = (o i).2.val at hv
    have hs : (o i).2.val + (o i).2.val + 1 =
        (d.block (o i).1).topSize + (d.block (o i).1).bottomSize := by
      rw [Fin.val_rev] at hv
      omega
    rw [h]
    simp only [splitGram,hs,true_and,↓reduceIte]
    split <;> simp
  have e (j : Fin (p+q)) (hj : d.mirror o j ≠ j) : G j (d.mirror o j) = 1 :=
    ClassicalFPP.SectionFour.unitarySplitGram_reflected_entry o j hj
  have e' := e (d.mirror o i) (by rw [d.mirror_involutive o i]; exact Ne.symm h)
  rw [d.mirror_involutive o i] at e'
  rw [e i h,e',one_mul]

theorem splitGram_sandwich (M : UnitaryMatrixLie p q) (i j : Fin (p+q)) :
    (G * M * G) i j =
      G i (d.mirror o i) * M (d.mirror o i) (d.mirror o j) * G (d.mirror o j) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (d.mirror o j)]
  · rw [Matrix.mul_apply,Finset.sum_eq_single (d.mirror o i)]
    · intro k _ hk
      rw [splitGram_off _ _ _ _ hk,zero_mul]
    simp
  · intro k _ hk
    rw [splitGram_off,mul_zero]
    intro he
    exact hk ((d.mirror_involutive o k).symm.trans (congrArg (d.mirror o) he.symm))
  simp

theorem splitGram_diagonal (M : UnitaryMatrixLie p q) (i : Fin (p+q)) :
    (G * M * G) i i = M (d.mirror o i) (d.mirror o i) := by
  rw [splitGram_sandwich,mul_comm _ (G (d.mirror o i) i),← mul_assoc,
    mul_comm _ (G i (d.mirror o i)),splitGram_pair,one_mul]

end ClassicalFPP.UnitaryBlockDatum
