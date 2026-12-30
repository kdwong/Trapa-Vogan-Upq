import AlgebraicFPP.Symplectic.DualAmbient

/-! Matrix entries of the real structure after reversing the compact flag. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q
local notation "Kpts" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)

open UnitaryCompactCoordinates
local notation "W" => (flagElement p q : UnitaryMatrixLie p q)
local notation "π" => reverseRows p q


private theorem signature_diag (p q : ℕ) :
    unitarySignatureMatrix p q = diagonal fun i ↦ unitarySignatureMatrix p q i i := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ he]
  have hn := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).symm.injective.ne he
  cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
    simp [unitarySignatureMatrix,unitaryBlockDiagonal,hi,hj,Matrix.one_apply] at hn ⊢ <;>
    simp [hn]

theorem real_entry (C : UnitaryMatrixCoordinates F) (x : g) (i j : Fin (p+q)) :
    C.lie (F.conjugation.lie x) i j = -(J i i * conj (C.lie x j i) * J j j) := by
  rw [C.lieConjugation,Matrix.neg_apply,signature_diag,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Matrix.conjTranspose_apply,diagonal_apply_eq,diagonal_apply_eq]
  rfl

theorem real_zero (C : UnitaryMatrixCoordinates F) {x : g} {i j : Fin (p+q)}
    (e : C.lie x j i = 0) : C.lie (F.conjugation.lie x) i j = 0 := by
  rw [C.real_entry,e,map_zero,mul_zero,zero_mul,neg_zero]

theorem real_zero_iff (C : UnitaryMatrixCoordinates F) (x : g) (i j : Fin (p+q)) :
    C.lie (F.conjugation.lie x) i j = 0 ↔ C.lie x j i = 0 := by
  refine ⟨fun h ↦ ?_,C.real_zero⟩
  have he := C.real_zero h
  rwa [F.conjugation.involutive] at he

namespace BlockInductionCoordinates

theorem reverse_entry (x : g) (i j : Fin (p+q)) :
    C.lie (Q.conjugateAmbient.lie x) (π i) (π j) = C.lie (F.conjugation.lie x) i j := by
  change C.lie (R.adjointEquiv C.flagPoint (F.conjugation.lie x)) (π i) (π j) = _
  rw [C.flag_adjoint_entry,reverseRows_twice,reverseRows_twice]

/-- Reversal interchanges the row and column conditions on the blocks. -/
theorem reverse_zeros (U : LieSubalgebra ℂ g)
    (a : Fin d.length → Fin d.length → Prop)
    (ha : ∀ x, x ∈ U ↔ ∀ i j, a (d.coordinateBlock i) (d.coordinateBlock j) → C.lie x i j = 0)
    (b : Fin d.dual.length → Fin d.dual.length → Prop)
    (hb : ∀ i j : Fin d.length, b i.rev j.rev ↔ a j i) (x : g) :
    x ∈ Q.conjugateAmbient.image U ↔
      ∀ i j, b (d.dual.coordinateBlock i) (d.dual.coordinateBlock j) → C.lie x i j = 0 := by
  obtain ⟨y,rfl⟩ := Q.conjugateAmbient.lie.surjective x
  rw [Q.conjugateAmbient.image_iff,ha]
  constructor
  · intro h i j hij
    obtain ⟨i,rfl⟩ := (π).surjective i
    obtain ⟨j,rfl⟩ := (π).surjective j
    rw [reverseRows_block,reverseRows_block,hb] at hij
    rw [Q.reverse_entry,C.real_zero_iff]
    exact h j i hij
  intro h i j hij
  have he := h (π j) (π i)
  rw [reverseRows_block,reverseRows_block,hb,Q.reverse_entry,C.real_zero_iff] at he
  exact he hij

theorem reversed_parabolic (x : g) : x ∈ Q.conjugateAmbient.image Q.parabolic ↔
    ∀ i j, d.dual.coordinateBlock i < d.dual.coordinateBlock j → C.lie x i j = 0 :=
  Q.reverse_zeros _ (· < ·) Q.parabolic_entries (· < ·) (fun _ _ ↦ Fin.rev_lt_rev) x

theorem reversed_levi (x : g) : x ∈ Q.conjugateAmbient.image Q.levi ↔
    ∀ i j, d.dual.coordinateBlock i ≠ d.dual.coordinateBlock j → C.lie x i j = 0 :=
  Q.reverse_zeros _ (· ≠ ·) Q.levi_entries (· ≠ ·)
    (by intro i j; simp only [ne_eq,Fin.rev_injective.eq_iff]; exact not_congr eq_comm) x

theorem reversed_radical (x : g) : x ∈ Q.conjugateAmbient.image Q.radical ↔
    ∀ i j, ¬ d.dual.coordinateBlock j < d.dual.coordinateBlock i → C.lie x i j = 0 :=
  Q.reverse_zeros _ (fun i j ↦ ¬ j < i) Q.radical_entries
    (fun i j ↦ ¬ j < i) (fun _ _ ↦ not_congr Fin.rev_lt_rev) x

end BlockInductionCoordinates
end UnitaryMatrixCoordinates
end ClassicalFPP
