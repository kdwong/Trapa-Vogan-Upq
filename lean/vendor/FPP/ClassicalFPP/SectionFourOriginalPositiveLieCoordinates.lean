import ClassicalFPP.SectionFourSignedSymplecticCayley

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ) (ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "N" => Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ

def originalSignedSymplecticCoordinates : g ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin r) ℂ :=
  (symplecticComplexification (I := Fin r)).trans (signedSymplecticCayley ε hε)

private theorem grading_square :
    symplecticBlockGrading (Fin r) * symplecticBlockGrading (Fin r) = 1 := by
  simp [symplecticBlockGrading, Matrix.fromBlocks_multiply]

private theorem grading_bracket_iff (Y : N) :
    ⁅symplecticBlockGrading (Fin r), Y⁆ = 0 ↔
      symplecticBlockGrading (Fin r) * Y * symplecticBlockGrading (Fin r) = Y := by
  change symplecticBlockGrading (Fin r) * Y - Y * symplecticBlockGrading (Fin r) = 0 ↔ _
  constructor
  · intro h
    rw [sub_eq_zero.mp h, Matrix.mul_assoc, grading_square, Matrix.mul_one]
  · intro h
    apply sub_eq_zero.mpr
    have he := congrArg (fun Z : N ↦ Z * symplecticBlockGrading (Fin r)) h
    simpa only [Matrix.mul_assoc, grading_square, Matrix.mul_one] using he

local notation "F" => originalSignedSymplecticCoordinates r ε hε

theorem originalSignedSymplecticCoordinates_mem (a : ℝ) (ha : a ≠ 0)
    (hc : ∀ i, c i = a * ε i) (Y : g) :
    Y ∈ originalRotationLeviLie r c ↔
      (F Y).val.toBlocks₁₂ = 0 ∧ (F Y).val.toBlocks₂₁ = 0 := by
  let e : N ≃ₗ⁅ℂ⁆ N :=
    ((signedSymplecticCayleyMatrix ε).lieConj (signedSymplecticCayleyInvertible ε hε)).symm
  have he (Z : N) : e Z = signedSymplecticCayleyInverse ε * Z * signedSymplecticCayleyMatrix ε := by
    change ((signedSymplecticCayleyMatrix ε).lieConj
      (signedSymplecticCayleyInvertible ε hε)).symm Z = _
    rw [Matrix.lieConj_symm_apply, signedSymplecticCayley_nonsing_inv ε hε]
  have hH : e ((weightedRotation c).map (algebraMap ℝ ℂ)) =
      ((a : ℂ) * Complex.I) • symplecticBlockGrading (Fin r) := by
    rw [he, show c = fun i ↦ a * ε i from funext hc,
      signedSymplecticCayley_diagonalizes_rotation ε hε a]
  have hY : e (symplecticComplexification Y).val = (F Y).val :=
    (he _).trans (signedSymplecticCayley_apply ε hε (symplecticComplexification Y)).symm
  have hb : ⁅(weightedRotation c).map (algebraMap ℝ ℂ), (symplecticComplexification Y).val⁆ = 0 ↔
      ⁅((a : ℂ) * Complex.I) • symplecticBlockGrading (Fin r), (F Y).val⁆ = 0 := by
    have hm : e ⁅(weightedRotation c).map (algebraMap ℝ ℂ), (symplecticComplexification Y).val⁆ =
        ⁅((a : ℂ) * Complex.I) • symplecticBlockGrading (Fin r), (F Y).val⁆ := by
      rw [LieEquiv.map_lie, hH, hY]
    constructor
    · intro h
      rw [← hm, h, map_zero]
    · intro h
      apply e.injective
      change e ⁅(weightedRotation c).map (algebraMap ℝ ℂ), (symplecticComplexification Y).val⁆ = e 0
      rw [hm, h, map_zero]
  have hn : (a : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast ha) Complex.I_ne_zero
  have hs : ((a : ℂ) * Complex.I) • ⁅symplecticBlockGrading (Fin r), (F Y).val⁆ = 0 ↔
      ⁅symplecticBlockGrading (Fin r), (F Y).val⁆ = 0 := by
    constructor
    · intro h
      exact (smul_eq_zero.mp h).resolve_left hn
    · intro h
      rw [h, smul_zero]
  rw [mem_originalRotationLeviLie_matrix, commute_iff_eq, ← sub_eq_zero]
  change ⁅(weightedRotation c).map (algebraMap ℝ ℂ), (symplecticComplexification Y).val⁆ = 0 ↔ _
  rw [hb, smul_lie, hs, grading_bracket_iff, symplecticBlockGrading_fixed_iff]

variable (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i)

include a ha hc in
theorem originalSignedSymplecticCoordinates_eq_Levi (Y : originalRotationLeviLie r c) :
    F Y.val = symplecticLevi (F Y.val).val.toBlocks₁₁ :=
  symplectic_compact_eq_Levi _
    ((originalSignedSymplecticCoordinates_mem r c ε hε a ha hc Y.val).mp Y.property)

def originalPositiveLeviMatrix : originalRotationLeviLie r c →ₗ⁅ℂ⁆ M where
  toFun Y := (F Y.val).val.toBlocks₁₁
  map_add' Y Z := by
    change (F (Y.val + Z.val)).val.toBlocks₁₁ = _
    rw [map_add]
    rfl
  map_smul' z Y := by
    change (F (z • Y.val)).val.toBlocks₁₁ = _
    rw [map_smul]
    rfl
  map_lie' {Y Z} := by
    change (F ⁅Y.val, Z.val⁆).val.toBlocks₁₁ = _
    rw [(F).map_lie]
    have hy := originalSignedSymplecticCoordinates_eq_Levi r c ε hε a ha hc Y
    have hz := originalSignedSymplecticCoordinates_eq_Levi r c ε hε a ha hc Z
    conv_lhs => rw [hy, hz, ← symplecticLevi.map_lie]
    rfl

theorem originalPositiveLeviMatrix_bijective :
    Function.Bijective (originalPositiveLeviMatrix r c ε hε a ha hc) := by
  constructor
  · intro Y Z h
    apply Subtype.ext
    apply (F).injective
    calc
      _ = symplecticLevi ((originalPositiveLeviMatrix r c ε hε a ha hc) Y) :=
        originalSignedSymplecticCoordinates_eq_Levi r c ε hε a ha hc Y
      _ = symplecticLevi ((originalPositiveLeviMatrix r c ε hε a ha hc) Z) := congrArg symplecticLevi h
      _ = _ := (originalSignedSymplecticCoordinates_eq_Levi r c ε hε a ha hc Z).symm
  · intro A
    let Y := (F).symm (symplecticLevi A)
    have hy : Y ∈ originalRotationLeviLie r c :=
      (originalSignedSymplecticCoordinates_mem r c ε hε a ha hc Y).mpr (by
        dsimp only [Y]
        rw [(F).apply_symm_apply]
        exact ⟨rfl, rfl⟩)
    refine ⟨⟨Y, hy⟩, ?_⟩
    change (F Y).val.toBlocks₁₁ = A
    dsimp only [Y]
    rw [(F).apply_symm_apply]
    rfl

/-- The full original positive rotation centralizer in its defining complex coordinates. -/
def originalPositiveLeviLieEquiv : originalRotationLeviLie r c ≃ₗ⁅ℂ⁆ M :=
  LieEquiv.ofBijective (originalPositiveLeviMatrix r c ε hε a ha hc)
    (originalPositiveLeviMatrix_bijective r c ε hε a ha hc)

theorem originalPositiveLeviLieEquiv_Levi (Y : originalRotationLeviLie r c) :
    F Y.val = symplecticLevi (originalPositiveLeviLieEquiv r c ε hε a ha hc Y) :=
  originalSignedSymplecticCoordinates_eq_Levi r c ε hε a ha hc Y

def originalPositiveFactorLieEquiv (p q : ℕ) (a : ℝ) (ha : 0 < a) :=
  originalPositiveLeviLieEquiv (p + q) (compactFactorSignedLevel p q a) (compactFactorSigns p q)
    (compactFactorSigns_square p q) a (ne_of_gt ha) (compactFactorSignedLevel_eq_mul_sign p q a)

end ClassicalFPP.SectionFour
