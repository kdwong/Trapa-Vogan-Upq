import ClassicalFPP.SectionFourCompactLeviProduct
import ClassicalFPP.SectionFourOriginalRealConjugation

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)

local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "L" => originalRotationLeviLie n c
local notation "L₁" => originalRotationLeviLie p (c₁)
local notation "L₂" => originalRotationLeviLie q (c₂)
local notation "E" => compactLeviProductMatrixReindex e ℂ
local notation "R" => (weightedRotation c).map (algebraMap ℝ ℂ)

abbrev contentLeviMatrix {r : ℕ} {s : Fin r → ℝ} (Z : originalRotationLeviLie r s) :=
  (symplecticComplexification Z.val).val

private theorem leviMatrix_injective {r : ℕ} (s : Fin r → ℝ) :
    Function.Injective (contentLeviMatrix (s := s)) := by
  intro x y h
  exact Subtype.ext (symplecticComplexification.injective (Subtype.ext h))

private theorem leviMatrix_add {r : ℕ} {s : Fin r → ℝ} (X Y : originalRotationLeviLie r s) :
    contentLeviMatrix (X + Y) = contentLeviMatrix X + contentLeviMatrix Y := by
  change (symplecticComplexification (X.val + Y.val)).val = _
  rw [map_add]
  rfl

private theorem leviMatrix_smul {r : ℕ} {s : Fin r → ℝ} (a : ℂ) (X : originalRotationLeviLie r s) :
    contentLeviMatrix (a • X) = a • contentLeviMatrix X := by
  change (symplecticComplexification (a • X.val)).val = _
  rw [map_smul]
  rfl

private theorem leviMatrix_lie {r : ℕ} {s : Fin r → ℝ} (X Y : originalRotationLeviLie r s) :
    contentLeviMatrix ⁅X, Y⁆ = ⁅contentLeviMatrix X, contentLeviMatrix Y⁆ := by
  change (symplecticComplexification ⁅X.val, Y.val⁆).val = _
  rw [LieEquiv.map_lie]
  rfl

private theorem joined_matrix_symplectic (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ) :
    (E).symm (Matrix.fromBlocks A 0 0 B) ∈ LieAlgebra.Symplectic.sp (Fin n) ℂ ↔
      A ∈ LieAlgebra.Symplectic.sp (Fin p) ℂ ∧ B ∈ LieAlgebra.Symplectic.sp (Fin q) ℂ := by
  simp only [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  change ((E).symm (Matrix.fromBlocks A 0 0 B)).transpose * Matrix.J (Fin n) ℂ =
    Matrix.J (Fin n) ℂ * (-((E).symm (Matrix.fromBlocks A 0 0 B))) ↔
      A.transpose * Matrix.J (Fin p) ℂ = Matrix.J (Fin p) ℂ * (-A) ∧
        B.transpose * Matrix.J (Fin q) ℂ = Matrix.J (Fin q) ℂ * (-B)
  rw [← (E).injective.eq_iff]
  simp only [map_mul, map_neg, show ∀ X, (E) X.transpose = ((E) X).transpose from fun _ ↦ rfl,
    compactLeviProductMatrixReindex_J, AlgEquiv.apply_symm_apply, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, neg_zero, zero_add, add_zero, Matrix.fromBlocks_inj, true_and]

private theorem joined_matrix_commute (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ) :
    Commute (R) ((E).symm (Matrix.fromBlocks A 0 0 B)) ↔
      Commute ((weightedRotation (c₁)).map (algebraMap ℝ ℂ)) A ∧
      Commute ((weightedRotation (c₂)).map (algebraMap ℝ ℂ)) B := by
  change R * _ = _ * R ↔ _
  rw [← (E).injective.eq_iff]
  simp only [map_mul, compactLeviProductMatrixReindex_rotation, AlgEquiv.apply_symm_apply,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_inj, true_and]
  rfl

private def joined_levi (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ)
    (hA : A ∈ LieAlgebra.Symplectic.sp (Fin p) ℂ) (hB : B ∈ LieAlgebra.Symplectic.sp (Fin q) ℂ)
    (hcA : Commute ((weightedRotation (c₁)).map (algebraMap ℝ ℂ)) A)
    (hcB : Commute ((weightedRotation (c₂)).map (algebraMap ℝ ℂ)) B) : L :=
  ⟨symplecticComplexification.symm ⟨(E).symm (Matrix.fromBlocks A 0 0 B),
    (joined_matrix_symplectic e A B).mpr ⟨hA, hB⟩⟩,
    (mem_originalRotationLeviLie_matrix n c _).mpr (by
      rw [LieEquiv.apply_symm_apply]
      exact (joined_matrix_commute c e A B).mpr ⟨hcA, hcB⟩)⟩

private theorem joined_levi_matrix (A : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (B : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ) (hA hB hcA hcB) :
    contentLeviMatrix (joined_levi c e A B hA hB hcA hcB) = (E).symm (Matrix.fromBlocks A 0 0 B) := by
  change (symplecticComplexification (symplecticComplexification.symm _)).val = _
  rw [LieEquiv.apply_symm_apply]

/-- Inclusion of the two original rotation centralizers by the direct
sum of their defining matrices. -/
def contentLeviProductLieJoin : (L₁ × L₂) →ₗ⁅ℂ⁆ L where
  toFun Z := joined_levi c e (contentLeviMatrix Z.1) (contentLeviMatrix Z.2)
    (symplecticComplexification Z.1.val).property (symplecticComplexification Z.2.val).property
    ((mem_originalRotationLeviLie_matrix p (c₁) _).mp Z.1.property)
    ((mem_originalRotationLeviLie_matrix q (c₂) _).mp Z.2.property)
  map_add' X Y := by
    apply leviMatrix_injective c
    apply (E).injective
    simp only [leviMatrix_add, joined_levi_matrix, Prod.fst_add, Prod.snd_add,
      map_add (E), AlgEquiv.apply_symm_apply]
    ext (i | i) (j | j) <;> simp
  map_smul' a X := by
    apply leviMatrix_injective c
    apply (E).injective
    simp only [RingHom.id_apply, joined_levi_matrix, Prod.smul_fst, Prod.smul_snd,
      leviMatrix_smul, map_smul (E), AlgEquiv.apply_symm_apply]
    ext (i | i) (j | j) <;> simp
  map_lie' {X Y} := by
    apply leviMatrix_injective c
    apply (E).injective
    have h₁ : ⁅X, Y⁆.1 = ⁅X.1, Y.1⁆ := rfl
    have h₂ : ⁅X, Y⁆.2 = ⁅X.2, Y.2⁆ := rfl
    simp only [joined_levi_matrix, leviMatrix_lie, h₁, h₂, Ring.lie_def, map_mul (E), map_sub (E),
      AlgEquiv.apply_symm_apply, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add]
    ext (i | i) (j | j) <;> simp

theorem contentLeviProductLieJoin_matrix (Z : L₁ × L₂) :
    contentLeviMatrix (contentLeviProductLieJoin c e Z) =
      (E).symm (Matrix.fromBlocks (contentLeviMatrix Z.1) 0 0 (contentLeviMatrix Z.2)) := by
  exact joined_levi_matrix c e (contentLeviMatrix Z.1) (contentLeviMatrix Z.2)
    (symplecticComplexification Z.1.val).property (symplecticComplexification Z.2.val).property
    ((mem_originalRotationLeviLie_matrix p (c₁) _).mp Z.1.property)
    ((mem_originalRotationLeviLie_matrix q (c₂) _).mp Z.2.property)

/-- The product inclusion respects the original real forms. -/
theorem contentLeviProductLieJoin_conjugation (Z : L₁ × L₂) :
    originalRotationLeviConjugation n c (contentLeviProductLieJoin c e Z) =
      contentLeviProductLieJoin c e
        (originalRotationLeviConjugation p (c₁) Z.1,
          originalRotationLeviConjugation q (c₂) Z.2) := by
  have hc {r : ℕ} {s : Fin r → ℝ} (Y : originalRotationLeviLie r s) :
      contentLeviMatrix (originalRotationLeviConjugation r s Y) = (contentLeviMatrix Y).map (starRingEnd ℂ) :=
    symplecticComplexification_conjugation r Y.val
  apply leviMatrix_injective c
  rw [hc, contentLeviProductLieJoin_matrix, contentLeviProductLieJoin_matrix, hc, hc]
  apply (E).injective
  have hm : ∀ X : Matrix ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q))
      ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q)) ℂ,
      (E) (((E).symm X).map (starRingEnd ℂ)) = X.map (starRingEnd ℂ) := by
    intro X
    change (E) ((E).symm (X.map (starRingEnd ℂ))) = _
    exact (E).apply_symm_apply _
  rw [hm, AlgEquiv.apply_symm_apply]
  ext (i | i) (j | j) <;> simp

private theorem weightedRotation_square (r : ℕ) (s : Fin r → ℝ) :
    ((weightedRotation s).map (algebraMap ℝ ℂ)) ^ 2 =
      Matrix.diagonal (fun k : Fin r ⊕ Fin r ↦ -((Sum.elim s s k : ℝ) : ℂ) ^ 2) := by
  simp only [weightedRotation, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.diagonal_map (map_zero _), pow_two, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_neg]
  rw [Matrix.fromBlocks_diagonal]
  congr 1
  funext k
  cases k <;> simp

private theorem rotation_cross_entry_zero (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hM : Commute R M) (i j : Fin n ⊕ Fin n)
    (hij : |Sum.elim c c i| ≠ |Sum.elim c c j|) :
    M i j = 0 := by
  have h := (hM.pow_left 2).eq
  rw [weightedRotation_square] at h
  have hh := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ X i j) h
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  have hsq : (Sum.elim c c i)^2 ≠ (Sum.elim c c j)^2 := by
    intro he
    exact hij ((sq_eq_sq_iff_abs_eq_abs _ _).mp he)
  have hdiff : -((Sum.elim c c i : ℝ) : ℂ)^2 - -((Sum.elim c c j : ℝ) : ℂ)^2 ≠ 0 := by
    intro he
    apply hsq
    have h' := neg_injective (sub_eq_zero.mp he)
    exact_mod_cast h'
  have hz : (-((Sum.elim c c i : ℝ) : ℂ)^2 - -((Sum.elim c c j : ℝ) : ℂ)^2) * M i j = 0 := by
    rw [sub_mul]
    exact sub_eq_zero.mpr (hh.trans (mul_comm _ _))
  exact (mul_eq_zero.mp hz).resolve_left hdiff

private theorem leviMatrix_separate (habs : ∀ i j, |c₁ i| ≠ |c₂ j|) (Z : L) :
    (E) (contentLeviMatrix Z) = Matrix.fromBlocks ((E) (contentLeviMatrix Z)).toBlocks₁₁ 0 0
      ((E) (contentLeviMatrix Z)).toBlocks₂₂ := by
  have h := (mem_originalRotationLeviLie_matrix n c _).mp Z.property
  ext ((i | i) | (j | j)) ((k | k) | (l | l))
  all_goals
    first
    | rfl
    | exact rotation_cross_entry_zero c _ h _ _ (habs _ _)
    | exact rotation_cross_entry_zero c _ h _ _ (habs _ _).symm

/-- When the absolute contents of the two factors are disjoint, the
original complex Levi is the direct product of the two centralizers. -/
def contentLeviProductLieEquiv (habs : ∀ i j, |c₁ i| ≠ |c₂ j|) : (L₁ × L₂) ≃ₗ⁅ℂ⁆ L :=
  LieEquiv.ofBijective (contentLeviProductLieJoin c e) (by
    constructor
    · intro X Y h
      have he := congrArg (fun Z : L ↦ (E) (contentLeviMatrix Z)) h
      simp only [contentLeviProductLieJoin_matrix, AlgEquiv.apply_symm_apply, Matrix.fromBlocks_inj] at he
      exact Prod.ext (leviMatrix_injective (c₁) he.1) (leviMatrix_injective (c₂) he.2.2.2)
    · intro Z
      let A := ((E) (contentLeviMatrix Z)).toBlocks₁₁
      let B := ((E) (contentLeviMatrix Z)).toBlocks₂₂
      have he : (E).symm (Matrix.fromBlocks A 0 0 B) = contentLeviMatrix Z := by
        apply (E).injective
        rw [AlgEquiv.apply_symm_apply, leviMatrix_separate c e habs Z]
      have hsp := (joined_matrix_symplectic e A B).mp
        (he.symm ▸ (symplecticComplexification Z.val).property)
      have hc := (joined_matrix_commute c e A B).mp
        (he.symm ▸ (mem_originalRotationLeviLie_matrix n c _).mp Z.property)
      let X := symplecticComplexification.symm ⟨A, hsp.1⟩
      let Y := symplecticComplexification.symm ⟨B, hsp.2⟩
      have hx : X ∈ L₁ := (mem_originalRotationLeviLie_matrix p (c₁) X).mpr (by
        dsimp only [X]; rw [LieEquiv.apply_symm_apply]; exact hc.1)
      have hy : Y ∈ L₂ := (mem_originalRotationLeviLie_matrix q (c₂) Y).mpr (by
        dsimp only [Y]; rw [LieEquiv.apply_symm_apply]; exact hc.2)
      refine ⟨(⟨X, hx⟩, ⟨Y, hy⟩), leviMatrix_injective c ?_⟩
      rw [contentLeviProductLieJoin_matrix]
      change (E).symm (Matrix.fromBlocks (symplecticComplexification X).val 0 0
        (symplecticComplexification Y).val) = _
      simpa only [X, Y, LieEquiv.apply_symm_apply] using he)

end ClassicalFPP.SectionFour
