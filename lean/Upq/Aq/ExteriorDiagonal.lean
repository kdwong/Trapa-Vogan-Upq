import Upq.Aq.ExteriorAction
import Upq.Aq.CharacterTensor
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! # Torus weights of a defining exterior power or its dual -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {δ : ℤ} {m : ℕ}
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}

def slots (e : α ≃ Fin n) (S : Set.powersetCard (Fin n) m) (i : α) := decide (e i ∈ S.val)

omit [DecidableEq α] in
private theorem slot_count (e : α ≃ Fin n) (s : α → Bool) :
    ∑ i, (s i).toNat = (univ.filter fun j ↦ s (e.symm j) = true).card := by
  rw [← Nat.cast_id (univ.filter _).card,← sum_boole]
  apply Fintype.sum_equiv e
  intro i
  simp only [e.symm_apply_apply]
  cases s i <;> simp

theorem exterior_basis_sum (e : α ≃ Fin n) (δ : ℤ) (m : ℕ) :
    exterior (α := α) δ m =
      ∑ S : Set.powersetCard (Fin n) m, AddMonoidAlgebra.single (shift δ (slots e S)) 1 := by
  rw [exterior,← sum_filter]
  symm
  refine sum_bij (fun S _ ↦ slots e S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S _
    simp only [mem_filter,mem_univ,true_and,slot_count e]
    simp [slots]
  · intro S _ R _ h
    apply Subtype.ext
    ext i
    have hh := congrFun h (e.symm i)
    simpa [slots] using hh
  intro s hs
  let T := univ.filter fun j ↦ s (e.symm j) = true
  have ht : T.card = m := (slot_count e s).symm.trans (mem_filter.mp hs).2
  refine ⟨⟨T,ht⟩,mem_univ _,funext fun i ↦ ?_⟩
  simp [slots,T]

attribute [local instance 100] LieRing.ofAssociativeRing
variable (P : Parabolic G I) (e : α ≃ Fin (p+q))

abbrev coordinate (a : α) := P.into (P.lieDiagonal (Pi.single (e a) 1))

omit [Fintype α] [DecidableEq α] in
theorem diagonal_basis (hd : δ = 1 ∨ δ = -1) (a : α) (i : Fin (p+q)) :
    defining G δ (coordinate P e a).val (Pi.basisFun ℂ _ i) =
      (if e a = i then (δ:ℂ) else 0) • Pi.basisFun ℂ _ i := by
  have he : G.coords.lie (coordinate P e a).val = Matrix.diagonal (Pi.single (e a) 1) :=
    G.coords.lie.apply_symm_apply _
  rcases hd with rfl|rfl <;>
    simp only [defining,he,if_true,Matrix.diagonal_transpose,
      Matrix.mulVecLin_apply,Matrix.diagonal_mulVec_single,Pi.basisFun_apply] <;>
    by_cases h : e a = i <;> simp [h,Ne.symm]

omit [Fintype α] [DecidableEq α] in
theorem wedge_basis (hd : δ = 1 ∨ δ = -1) (a : α) (S : Set.powersetCard (Fin (p+q)) m) :
    LieCochain.exteriorAction (defining G δ (coordinate P e a).val) m
      ((Pi.basisFun ℂ _).exteriorPower m S) =
      (shift δ (slots e S) a : ℂ) • (Pi.basisFun ℂ _).exteriorPower m S := by
  rw [LieCochain.exteriorAction_eigenbasis _ _ _ (diagonal_basis P e hd a)]
  by_cases h : e a ∈ S.val <;> simp [shift,slots,h]

end Upq.Aq.Pf.WeylTensor
end
