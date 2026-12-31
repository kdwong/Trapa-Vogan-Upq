import Upq.Aq.LeviPermutation
import Upq.Aq.ArbitraryCharacter

/-! # Diagonal characters and the determinant twist -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {β : Type} {p q : ℕ} {G : UnitaryPair p q} {J : Columns} (P : Parabolic G J)
  (u : β ≃ Fin (p+q))
variable (Z : Representations.{0} P.pair) {s : Type} [Fintype s]
  (b : Module.Basis s ℂ Z.V) (w : s → β → ℤ)

omit [Fintype s] in
private theorem twist_basis (hw : ∀ i j, Z.action (P.diagonal (u i)) (b j) = (w j i:ℂ) • b j)
    (i : β) (j : s) :
    (P.N.normalizedInflationFunctor.obj Z).action (coordinate P u i) (b j) =
      (((w j i + detWeight J (P.layout.block (u i)) : ℤ):ℂ)) • b j := by
  rw [coordinate_unit]
  refine (P.normalized_apply Z (P.diagonal (u i)) (b j)).trans ?_
  have he : P.N.determinant.differential (P.into (P.diagonal (u i))) =
      (detWeight J (P.layout.block (u i)) : ℂ) :=
    (P.determinant_root (i := u i) le_rfl).trans (if_pos rfl)
  rw [he,hw,← add_smul,Int.cast_add]


theorem inducing_basis (hw : ∀ i j, Z.action (P.diagonal (u i)) (b j) = (w j i:ℂ) • b j) :
    inducing P u Z =
      ∑ j, AddMonoidAlgebra.single (w j + fun i ↦ detWeight J (P.layout.block (u i))) 1 := by
  have hz : FiniteDimensional ℂ Z.V := Module.Finite.of_basis b
  have : FiniteDimensional ℂ (P.N.normalizedInflationFunctor.obj Z).V := hz
  let d := fun i ↦ detWeight J (P.layout.block (u i))
  have hf := character_of_eigenbasis (A := fun i ↦
      (P.N.normalizedInflationFunctor.obj Z).action (coordinate P u i))
    (V := (P.N.normalizedInflationFunctor.obj Z).V) b
    (fun j ↦ w j + d) (twist_basis P u Z b w hw)
  exact moment_ext fun l ↦ (inducing_weights P u Z hz l).trans (hf l).symm

theorem inducing_line (h : P.character Z) :
    inducing P u Z = AddMonoidAlgebra.single (P.weight ∘ u) 1 := by
  have : FiniteDimensional ℂ Z.V := FiniteDimensional.of_finrank_eq_succ h.1
  let b := Module.finBasisOfFinrankEq ℂ Z.V h.1
  let x := fun i ↦ exponent J (P.layout.block (u i))
  rw [inducing_basis P u Z b (fun _ ↦ x) (fun i j ↦ P.differential_weight h (u i) (b j)),
    Fin.sum_univ_one]
  rfl

end Upq.Aq.Pf.WeylTensor
end
