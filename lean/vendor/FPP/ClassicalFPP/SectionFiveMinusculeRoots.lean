import ClassicalFPP.SectionFiveTransfer
import ClassicalFPP.SectionFourSymplecticRadical
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Lie.Matrix

/-! Root conditions for the minuscule defining representation in Lemma 5.1.
Tensor-product occurrence is not asserted here. -/

noncomputable section
open scoped BigOperators

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

def minusculeDefiningLieHom : LieAlgebra.Symplectic.sp I ℂ →ₗ⁅ℂ⁆
    Module.End ℂ (I ⊕ I → ℂ) :=
  (lieEquivMatrix' (R := ℂ) (n := I ⊕ I)).symm.toLieHom.comp
    (LieAlgebra.Symplectic.sp I ℂ).incl

theorem minusculeDefiningLieHom_injective : Function.Injective (minusculeDefiningLieHom (I := I)) :=
  (lieEquivMatrix' (R := ℂ) (n := I ⊕ I)).symm.injective.comp Subtype.val_injective

def minusculeDifferenceRoot (a b : I) : LieAlgebra.Symplectic.sp I ℂ :=
  SectionFour.symplecticLevi (Matrix.single a b 1)

def minusculeLongRoot (i : I) : LieAlgebra.Symplectic.sp I ℂ :=
  SectionFour.symplecticUpper (SectionFour.symmetricRoot i i)

def minusculeShift (μ : I → ℕ) (s : I ⊕ I) : I → ℤ :=
  fun j ↦ (μ j : ℤ) + Sum.elim (fun i ↦ if j = i then 1 else 0)
    (fun i ↦ if j = i then -1 else 0) s

omit [Fintype I] in
theorem minuscule_basis_ne_zero (s : I ⊕ I) : (Pi.single s 1 : I ⊕ I → ℂ) ≠ 0 := by
  intro h
  simpa using congrFun h s

theorem minuscule_basis_weight (a : I → ℂ) (s : I ⊕ I) :
    (SectionFour.symplecticLevi (Matrix.diagonal a)).val.toLin' (Pi.single s 1) =
      Sum.elim a (fun i ↦ -a i) s • Pi.single s 1 := by
  have he : (SectionFour.symplecticLevi (Matrix.diagonal a)).val =
      Matrix.diagonal (Sum.elim a (fun i ↦ -a i)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.diagonal, hij, eq_comm]
  rw [he, Matrix.toLin'_apply, Matrix.diagonal_mulVec_single]
  ext j
  by_cases hj : j = s <;> simp [hj]

theorem minusculeDifferenceRoot_square (a b : I) (hab : a ≠ b) :
    ((minusculeDifferenceRoot a b).val.toLin') ^ 2 = 0 := by
  rw [← Matrix.toLin'_pow]
  have he : (minusculeDifferenceRoot a b).val ^ 2 = 0 := by
    simp [minusculeDifferenceRoot, SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
      pow_two, Matrix.fromBlocks_multiply, Matrix.transpose_single,
      Matrix.single_mul_single_of_ne, hab, Ne.symm hab]
  rw [he]
  simp

theorem minusculeLongRoot_square (i : I) : ((minusculeLongRoot i).val.toLin') ^ 2 = 0 := by
  rw [← Matrix.toLin'_pow]
  have he : (minusculeLongRoot i).val ^ 2 = 0 := by
    simp [minusculeLongRoot, SectionFour.symplecticUpper, pow_two, Matrix.fromBlocks_multiply]
  rw [he]
  simp

theorem minusculeDifferenceRoot_basis_zero (a b : I) (s : I ⊕ I)
    (hp : s ≠ Sum.inl b) (hn : s ≠ Sum.inr a) :
    (minusculeDifferenceRoot a b).val.toLin' (Pi.single s 1) = 0 := by
  ext j
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  cases j <;> cases s <;>
    simp_all [minusculeDifferenceRoot, SectionFour.symplecticLevi,
      SectionFour.symplecticLeviMatrix, Matrix.fromBlocks, Matrix.single, eq_comm]

theorem minusculeLongRoot_basis_zero (i : I) (s : I ⊕ I) (hs : s ≠ Sum.inr i) :
    (minusculeLongRoot i).val.toLin' (Pi.single s 1) = 0 := by
  ext j
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  cases j <;> cases s <;>
    simp_all [minusculeLongRoot, SectionFour.symplecticUpper, SectionFour.symmetricRoot,
      Matrix.fromBlocks, Matrix.single, eq_comm]

theorem minusculeDifferenceRoot_basis_zero_iff (a b : I) (s : I ⊕ I) :
    (minusculeDifferenceRoot a b).val.toLin' (Pi.single s 1) = 0 ↔
      s ≠ Sum.inl b ∧ s ≠ Sum.inr a := by
  constructor
  · intro h
    constructor
    · rintro rfl
      have h' := congrFun h (Sum.inl a)
      simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one, minusculeDifferenceRoot,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single] using h'
    · rintro rfl
      have h' := congrFun h (Sum.inr b)
      simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one, minusculeDifferenceRoot,
        SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix, Matrix.fromBlocks,
        Matrix.single] using h'
  · exact fun h ↦ minusculeDifferenceRoot_basis_zero a b s h.1 h.2

theorem minusculeLongRoot_basis_zero_iff (i : I) (s : I ⊕ I) :
    (minusculeLongRoot i).val.toLin' (Pi.single s 1) = 0 ↔ s ≠ Sum.inr i := by
  constructor
  · intro h
    rintro rfl
    have h' := congrFun h (Sum.inl i)
    simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one, minusculeLongRoot,
      SectionFour.symplecticUpper, SectionFour.symmetricRoot, Matrix.fromBlocks,
      Matrix.single] using h'
  · exact minusculeLongRoot_basis_zero i s

theorem minusculeShift_flat_wall {n : ℕ} (μ : Weight (n + 1)) (s : Fin (n + 1) ⊕ Fin (n + 1))
    (hdom : Antitone (minusculeShift μ s)) (a : Fin n)
    (heq : μ a.castSucc = μ a.succ) : s ≠ Sum.inl a.succ ∧ s ≠ Sum.inr a.castSucc := by
  have h := hdom (Fin.castSucc_le_succ a)
  have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
  constructor <;> rintro rfl <;>
    simp [minusculeShift, hne, hne.symm, heq] at h

theorem minusculeShift_terminal_wall {n : ℕ} (μ : Weight (n + 1)) (s : Fin (n + 1) ⊕ Fin (n + 1))
    (hnonneg : ∀ j, 0 ≤ minusculeShift μ s j) (heq : μ (Fin.last n) = 0) :
    s ≠ Sum.inr (Fin.last n) := by
  rintro rfl
  simpa [minusculeShift, heq] using hnonneg (Fin.last n)

/-- The simple-root annihilation conditions for a defining weight vector. -/
def MinusculeRootPowers {n : ℕ} (μ : Weight (n + 1)) (s : Fin (n + 1) ⊕ Fin (n + 1)) : Prop :=
    (∀ a : Fin n, ((minusculeDifferenceRoot a.castSucc a.succ).val.toLin' ^
      (μ a.castSucc - μ a.succ + 1)) (Pi.single s 1) = 0) ∧
    ((minusculeLongRoot (Fin.last n)).val.toLin' ^ (μ (Fin.last n) + 1)) (Pi.single s 1) = 0

theorem minuscule_simple_root_powers {n : ℕ} (μ : Weight (n + 1)) (hμ : Antitone μ)
    (s : Fin (n + 1) ⊕ Fin (n + 1)) (hdom : Antitone (minusculeShift μ s))
    (hnonneg : ∀ j, 0 ≤ minusculeShift μ s j) : MinusculeRootPowers μ s := by
  constructor
  · intro a
    by_cases heq : μ a.castSucc = μ a.succ
    · have hs := minusculeShift_flat_wall μ s hdom a heq
      simpa only [heq, Nat.sub_self, zero_add, pow_one] using
        minusculeDifferenceRoot_basis_zero a.castSucc a.succ s hs.1 hs.2
    · have hle := hμ (Fin.castSucc_le_succ a)
      apply Module.End.pow_map_zero_of_le (k := 2) (by omega)
      rw [minusculeDifferenceRoot_square _ _ (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne)]
      rfl
  · by_cases heq : μ (Fin.last n) = 0
    · simpa only [heq, zero_add, pow_one] using minusculeLongRoot_basis_zero (Fin.last n) s
        (minusculeShift_terminal_wall μ s hnonneg heq)
    · apply Module.End.pow_map_zero_of_le (k := 2) (by omega)
      rw [minusculeLongRoot_square]
      rfl

/-- For the actual defining root operators, their required powers vanish
exactly for the dominant weights among `μ ± eᵢ`. -/
theorem minuscule_simple_root_powers_iff {n : ℕ} (μ : Weight (n + 1)) (hμ : Antitone μ)
    (s : Fin (n + 1) ⊕ Fin (n + 1)) :
    MinusculeRootPowers μ s ↔ Antitone (minusculeShift μ s) ∧
      ∀ j, 0 ≤ minusculeShift μ s j := by
  refine ⟨fun h ↦ ?_, fun h ↦ minuscule_simple_root_powers μ hμ s h.1 h.2⟩
  have hd : Antitone (minusculeShift μ s) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro a
    have hle := hμ (Fin.castSucc_le_succ a)
    by_cases heq : μ a.castSucc = μ a.succ
    · have hz : (minusculeDifferenceRoot a.castSucc a.succ).val.toLin' (Pi.single s 1) = 0 := by
        simpa only [heq, Nat.sub_self, zero_add, pow_one] using h.1 a
      have hs := (minusculeDifferenceRoot_basis_zero_iff a.castSucc a.succ s).mp hz
      rcases s with i | i
      · have hi : i ≠ a.succ := fun e ↦ hs.1 (congrArg Sum.inl e)
        simp only [minusculeShift, Sum.elim_inl, if_neg hi.symm]
        split_ifs <;> omega
      · have hi : i ≠ a.castSucc := fun e ↦ hs.2 (congrArg Sum.inr e)
        simp only [minusculeShift, Sum.elim_inr, if_neg hi.symm]
        split_ifs <;> omega
    · have hm : μ a.succ + 1 ≤ μ a.castSucc := by omega
      rcases s with i | i <;> simp only [minusculeShift, Sum.elim_inl, Sum.elim_inr] <;>
        split_ifs <;> omega
  refine ⟨hd, fun j ↦ le_trans ?_ (hd (Fin.le_last j))⟩
  by_cases heq : μ (Fin.last n) = 0
  · have hz : (minusculeLongRoot (Fin.last n)).val.toLin' (Pi.single s 1) = 0 := by
      simpa only [heq, zero_add, pow_one] using h.2
    have hs := (minusculeLongRoot_basis_zero_iff (Fin.last n) s).mp hz
    rcases s with i | i
    · simp only [minusculeShift, Sum.elim_inl, heq, Nat.cast_zero, zero_add]
      split_ifs <;> omega
    · have hi : i ≠ Fin.last n := fun e ↦ hs (congrArg Sum.inr e)
      simp [minusculeShift, heq, hi.symm]
  · rcases s with i | i <;> simp only [minusculeShift, Sum.elim_inl, Sum.elim_inr] <;>
      split_ifs <;> omega

end ClassicalFPP.SectionFive
