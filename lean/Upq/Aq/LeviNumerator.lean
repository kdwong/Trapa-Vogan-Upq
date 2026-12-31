import Upq.Aq.ParabolicWeights
import Mathlib.GroupTheory.Perm.Sign

/-! # Evaluation of shifted Levi characters in the regular chamber -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor

variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {α κ : Type}

/-- The regular chamber with ordering given by r inside each block. -/
def chamber (c : α → κ) (r x : α → ℤ) : Prop :=
  Function.Injective (fun i ↦ (c i,x i)) ∧
    ∀ i j, c i = c j → r i < r j → x i < x j

variable (c : α → κ) [Fintype α] [DecidableEq α]

/-- Alternation over the permutations preserving the Levi blocks.
The entries of x already include the shift by the half sum of roots. -/
def numerator (x : α → ℤ) : RingOf α :=
  ∑ σ : Perm α, if ∀ i, c (σ i) = c i then
    AddMonoidAlgebra.single (x ∘ σ) (σ.sign : ℤ) else 0

private theorem chamber_unique {r x : α → ℤ} (hr : chamber c r r)
    (hx : chamber c r x) (σ : Perm α) (hc : ∀ i, c (σ i) = c i)
    (hy : chamber c r (x ∘ σ)) : σ = 1 := by
  by_contra hn
  have h : (univ.filter fun i ↦ σ i ≠ i).Nonempty := by
    by_contra hs
    apply hn
    ext i
    exact by_contra fun hi ↦ hs ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image _ r h
  have hne := (mem_filter.mp hi).2
  have lt (j : α) (ha : c j = c i) (hb : σ j ≠ j) (hj : j ≠ i) : r i < r j :=
    lt_of_le_of_ne (hm j (mem_filter.mpr ⟨mem_univ _,hb⟩))
      (fun he ↦ hj (hr.1 (Prod.ext ha he.symm)))
  have hu := lt (σ i) (hc i) (fun eq ↦ hne (σ.injective eq)) hne
  have hn' : σ.symm i ≠ i := fun he ↦ hne (by simpa using (congrArg σ he).symm)
  have hc' : c (σ.symm i) = c i := by simpa using (hc (σ.symm i)).symm
  have hv := lt (σ.symm i) hc' (by simpa using Ne.symm hn') hn'
  have hl := hy.2 i (σ.symm i) hc'.symm hv
  exact (not_lt.mpr (hx.2 i (σ i) (hc i).symm hu).le) (by simpa using hl)

/-- The value of an alternating character is the sum of its regular
dominant coefficients times their prescribed values. -/
def onChamber (r : α → ℤ) (V : (α → ℤ) → Virtual G) : RingOf α →+ Virtual G where
  toFun F := F.coeff.sum fun x n ↦ n • (if chamber c r x then V x else 0)
  map_zero' := by simp
  map_add' F H := by
    rw [AddMonoidAlgebra.coeff_add,Finsupp.sum_add_index']
    · intros; simp
    · intros; exact add_smul _ _ _

theorem onChamber_numerator {r x : α → ℤ} (hr : chamber c r r)
    (V : (α → ℤ) → Virtual G) (hx : chamber c r x) :
    onChamber c r V (numerator c x) = V x := by
  have hs (y : α → ℤ) (n : ℤ) :
      onChamber c r V (AddMonoidAlgebra.single y n) =
        n • (if chamber c r y then V y else 0) := by
    change (AddMonoidAlgebra.single y n).coeff.sum
      (fun z b ↦ b • (if chamber c r z then V z else 0)) = _
    rw [AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index (by simp)]
  rw [numerator,map_sum,sum_eq_single 1]
  · simp [hs,hx]
  · intro σ _ hn
    split
    · next h =>
      rw [hs,if_neg fun hy ↦ hn (chamber_unique c hr hx σ h hy),smul_zero]
    · exact map_zero _
  · simp

/-- The integral shift in normalized parabolic coordinates. The
nilradical determinant is already part of the inducing character. -/
def chamberShift (c r : α → ℤ) (i : α) : ℤ :=
  (univ.filter fun j ↦ c j < c i ∨ c j = c i ∧ r j < r i).card

def shiftedCharacter (P : Parabolic G I) (e : α ≃ Fin (p+q)) (c r : α → ℤ)
    (Z : Representations.{0} P.pair) : RingOf α :=
  inducing P e Z * numerator c (chamberShift c r)

end Upq.Aq.Pf.WeylTensor
end
