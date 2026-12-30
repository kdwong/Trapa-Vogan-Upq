import ClassicalFPP.SectionFiveMinusculeOpposite
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The skew-Hermitian compact real form of the complex symplectic Lie algebra. -/

noncomputable section
open LieAlgebra Matrix Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "g" => LieAlgebra.Symplectic.sp I ℂ

instance compactSymplecticRealLieAlgebra : LieAlgebra ℝ g where
  lie_smul c X Y := by
    change ⁅X, (c : ℂ) • Y⁆ = (c : ℂ) • ⁅X, Y⁆
    exact lie_smul (c : ℂ) X Y

theorem symplectic_conjTranspose_mem (X : g) : X.val.conjTranspose ∈ LieAlgebra.Symplectic.sp I ℂ := by
  have hX := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at hX
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hX
  have hc := congrArg (fun M : Matrix (I ⊕ I) (I ⊕ I) ℂ ↦ M.map (starRingEnd ℂ)) hX
  have hneg : (-X.val).map (starRingEnd ℂ) = -(X.val.map (starRingEnd ℂ)) := by
    ext i j
    exact map_neg (starRingEnd ℂ) (X.val i j)
  have hY : X.val.map (starRingEnd ℂ) ∈ LieAlgebra.Symplectic.sp I ℂ := by
    change X.val.map (starRingEnd ℂ) ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (X.val.map (starRingEnd ℂ)).transpose * Matrix.J I ℂ =
      Matrix.J I ℂ * (-(X.val.map (starRingEnd ℂ)))
    simpa only [Matrix.map_mul, Matrix.map_J, hneg, Matrix.transpose_map] using hc
  have hn := (minusculeOpposite ⟨_, hY⟩).property
  rw [minusculeOpposite_apply] at hn
  have he : (X.val.map (starRingEnd ℂ)).transpose = X.val.conjTranspose := by
    ext i j
    rfl
  rw [he] at hn
  change X.val.conjTranspose ∈ (LieAlgebra.Symplectic.sp I ℂ).toSubmodule
  simpa only [neg_neg] using (LieAlgebra.Symplectic.sp I ℂ).neg_mem hn

def compactSymplecticAdjoint (X : g) : g := ⟨X.val.conjTranspose, symplectic_conjTranspose_mem X⟩

def compactSymplecticRealForm (I : Type*) [Fintype I] [DecidableEq I] :
    LieSubalgebra ℝ (LieAlgebra.Symplectic.sp I ℂ) where
  carrier := {X | X.val.conjTranspose = -X.val}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change (X.val + Y.val).conjTranspose = -(X.val + Y.val)
    rw [Matrix.conjTranspose_add, hX, hY, neg_add]
  smul_mem' := by
    intro c X hX
    change X.val.conjTranspose = -X.val at hX
    change ((c : ℂ) • X.val).conjTranspose = -((c : ℂ) • X.val)
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg]
  lie_mem' := by
    intro X Y hX hY
    change (X.val * Y.val - Y.val * X.val).conjTranspose = -(X.val * Y.val - Y.val * X.val)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY]
    noncomm_ring

local notation "k" => compactSymplecticRealForm I

@[simp] theorem compactSymplecticRealForm_mem (X : g) : X ∈ k ↔ X.val.conjTranspose = -X.val := Iff.rfl

def compactSymplecticRealPart (X : g) : k :=
  ⟨(1 / 2 : ℂ) • (X - compactSymplecticAdjoint X), by
    change ((1 / 2 : ℂ) • (X.val - X.val.conjTranspose)).conjTranspose =
      -((1 / 2 : ℂ) • (X.val - X.val.conjTranspose))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    simp only [star_div₀, star_one, star_ofNat]
    module⟩

def compactSymplecticImagPart (X : g) : k :=
  ⟨(-Complex.I) • ((1 / 2 : ℂ) • (X + compactSymplecticAdjoint X)), by
    change ((-Complex.I) • ((1 / 2 : ℂ) • (X.val + X.val.conjTranspose))).conjTranspose =
      -((-Complex.I) • ((1 / 2 : ℂ) • (X.val + X.val.conjTranspose)))
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    simp only [star_neg, star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I, neg_neg]
    module⟩

theorem compactSymplectic_parts (X : g) :
    (compactSymplecticRealPart X : g) + Complex.I • (compactSymplecticImagPart X : g) = X := by
  change (1 / 2 : ℂ) • (X - compactSymplecticAdjoint X) +
    Complex.I • ((-Complex.I) • ((1 / 2 : ℂ) • (X + compactSymplecticAdjoint X))) = X
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  module

end ClassicalFPP.SectionFive
