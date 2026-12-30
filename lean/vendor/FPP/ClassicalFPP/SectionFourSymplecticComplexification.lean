import ClassicalFPP.SectionFourSymplecticCayley
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexCartanRootSpaces

/-! Scalar extension of the concrete real symplectic Lie algebra and
compatibility with its negative-transpose involution. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem symplectic_mem_entries {R : Type*} [CommRing R]
    (X : Matrix (I ⊕ I) (I ⊕ I) R) :
    X ∈ LieAlgebra.Symplectic.sp I R ↔
      (∀ i j, X (.inr i) (.inr j) = -X (.inl j) (.inl i)) ∧
      (∀ i j, X (.inl i) (.inr j) = X (.inl j) (.inr i)) ∧
      (∀ i j, X (.inr i) (.inl j) = X (.inr j) (.inl i)) := by
  change X ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I R) ↔ _
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change X.transpose * Matrix.J I R = Matrix.J I R * (-X) ↔ _
  rw [← Matrix.fromBlocks_toBlocks X]
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add,
    Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hC, hD, _, hB⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      exact congrFun (congrFun hD.symm i) j
    · intro i j
      exact (congrFun (congrFun (neg_injective hB) j) i)
    · intro i j
      exact (congrFun (congrFun hC j) i)
  · rintro ⟨hD, hB, hC⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
    · exact hC j i
    · exact (hD i j).symm
    · change X.toBlocks₂₂ j i = -X.toBlocks₁₁ i j
      exact hD j i
    · exact congrArg Neg.neg (hB j i)

local notation "spR" => LieAlgebra.Symplectic.sp I ℝ
local notation "spC" => LieAlgebra.Symplectic.sp I ℂ

local instance symplecticComplexRealLieAlgebra : LieAlgebra ℝ spC where
  lie_smul c X Y := by
    change ⁅X, (c : ℂ) • Y⁆ = (c : ℂ) • ⁅X, Y⁆
    exact lie_smul (c : ℂ) X Y

/-- Applying a real linear functional to the entries preserves the
linear symplectic equations. -/
def symplecticComplexPart (p : ℂ →ₗ[ℝ] ℝ) : spC →ₗ[ℝ] spR where
  toFun X := ⟨fun i j ↦ p (X.val i j), by
    obtain ⟨hD, hB, hC⟩ := (symplectic_mem_entries X.val).mp X.property
    apply (symplectic_mem_entries _).mpr
    refine ⟨?_, fun i j ↦ congrArg p (hB i j), fun i j ↦ congrArg p (hC i j)⟩
    intro i j
    rw [hD, map_neg]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    exact map_add p _ _
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    exact map_smul p c _

/-- The original real symplectic matrices included in the complex ones. -/
def symplecticRealInclusion : spR →ₗ⁅ℝ⁆ spC where
  toFun X := ⟨fun i j ↦ (X.val i j : ℂ), by
    obtain ⟨hD, hB, hC⟩ := (symplectic_mem_entries X.val).mp X.property
    apply (symplectic_mem_entries _).mpr
    refine ⟨?_, fun i j ↦ congrArg Complex.ofReal (hB i j),
      fun i j ↦ congrArg Complex.ofReal (hC i j)⟩
    intro i j
    rw [hD, Complex.ofReal_neg]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    exact Complex.ofReal_add _ _
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    exact Complex.ofReal_mul _ _
  map_lie' {X Y} := by
    apply Subtype.ext
    ext i j
    change (((X.val * Y.val - Y.val * X.val) i j : ℝ) : ℂ) = _
    simp [Ring.lie_def, Matrix.mul_apply, Complex.ofReal_sub, Complex.ofReal_mul]

/-- Extension of scalars of the actual real matrix inclusion. -/
def symplecticComplexificationMap : (ℂ ⊗[ℝ] spR) →ₗ⁅ℂ⁆ spC where
  toLinearMap := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (spR →ₗ[ℝ] spC)).flip symplecticRealInclusion.toLinearMap)
  map_lie' {x y} := by
    let f : (ℂ ⊗[ℝ] spR) →ₗ[ℂ] spC := TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.lsmul ℂ (spR →ₗ[ℝ] spC)).flip symplecticRealInclusion.toLinearMap)
    have hf (c : ℂ) (X : spR) : f (c ⊗ₜ[ℝ] X) = c • symplecticRealInclusion X := by
      simp [f]
    change f ⁅x, y⁆ = ⁅f x, f y⁆
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a X =>
      induction y using TensorProduct.induction_on with
      | zero => rw [lie_zero (a ⊗ₜ[ℝ] X), map_zero, lie_zero]
      | tmul b Y =>
        rw [LieAlgebra.ExtendScalars.bracket_tmul, hf, hf, hf,
          symplecticRealInclusion.map_lie, smul_lie, lie_smul, smul_smul, mul_comm]
      | add y z hy hz => rw [lie_add (a ⊗ₜ[ℝ] X) y z, map_add, map_add, lie_add, hy, hz]
    | add x z hx hz => rw [add_lie, map_add, map_add, add_lie, hx, hz]

theorem symplecticComplexificationMap_tmul (c : ℂ) (X : spR) :
    symplecticComplexificationMap (c ⊗ₜ[ℝ] X) = c • symplecticRealInclusion X := by
  change (TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (spR →ₗ[ℝ] spC)).flip symplecticRealInclusion.toLinearMap))
      (c ⊗ₜ[ℝ] X) = _
  simp

theorem symplecticComplexificationMap_bijective :
    Function.Bijective (symplecticComplexificationMap (I := I)) := by
  constructor
  · apply (injective_iff_map_eq_zero symplecticComplexificationMap).mpr
    intro x hx
    let X := complexificationPart Complex.reLm x
    let Y := complexificationPart Complex.imLm x
    have he : x = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y := complexification_eq_parts x
    rw [he, map_add, symplecticComplexificationMap_tmul,
      symplecticComplexificationMap_tmul, one_smul] at hx
    have hX : X = 0 := by
      apply Subtype.ext
      ext i j
      have h := congrArg (fun Z : spC ↦ (Z.val i j).re) hx
      simpa [symplecticRealInclusion, Complex.mul_re] using h
    have hY : Y = 0 := by
      apply Subtype.ext
      ext i j
      have h := congrArg (fun Z : spC ↦ (Z.val i j).im) hx
      simpa [symplecticRealInclusion, Complex.mul_im] using h
    rw [he, hX, hY, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  · intro Z
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] symplecticComplexPart Complex.reLm Z +
      Complex.I ⊗ₜ[ℝ] symplecticComplexPart Complex.imLm Z, ?_⟩
    rw [map_add, symplecticComplexificationMap_tmul, symplecticComplexificationMap_tmul, one_smul]
    apply Subtype.ext
    ext i j
    apply Complex.ext <;> simp [symplecticComplexPart, symplecticRealInclusion,
      Complex.mul_re, Complex.mul_im]

/-- The complexified real symplectic Lie algebra in its actual matrix coordinates. -/
def symplecticComplexification : (ℂ ⊗[ℝ] spR) ≃ₗ⁅ℂ⁆ spC :=
  LieEquiv.ofBijective symplecticComplexificationMap symplecticComplexificationMap_bijective

theorem symplecticComplexification_tmul (c : ℂ) (X : spR) :
    symplecticComplexification (c ⊗ₜ[ℝ] X) = c • symplecticRealInclusion X :=
  symplecticComplexificationMap_tmul c X

theorem symplecticComplexification_theta
    (θ : spR ≃ₗ⁅ℝ⁆ spR) (hθ : ∀ X, (θ X).val = -X.val.transpose)
    (X : ℂ ⊗[ℝ] spR) :
    (symplecticComplexification (complexificationLieEquiv θ X)).val =
      -(symplecticComplexification X).val.transpose := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
    rw [complexificationLieEquiv_tmul, symplecticComplexification_tmul,
      symplecticComplexification_tmul]
    ext i j
    have h := congrFun (congrFun (hθ X) i) j
    simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
    simp [symplecticRealInclusion, h, Matrix.transpose_smul, Matrix.smul_apply]
  | add X Y hX hY =>
    rw [map_add, map_add, map_add]
    change (symplecticComplexification (complexificationLieEquiv θ X)).val +
      (symplecticComplexification (complexificationLieEquiv θ Y)).val =
      -((symplecticComplexification X).val + (symplecticComplexification Y).val).transpose
    rw [Matrix.transpose_add, neg_add, hX, hY]

end ClassicalFPP.SectionFour
