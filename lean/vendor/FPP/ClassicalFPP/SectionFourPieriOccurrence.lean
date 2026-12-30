import ClassicalFPP.SectionFourDualPieriRoots
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Lie.TensorProduct

/-! The general tensor-product occurrence input and its two symmetric-square
applications. The general multiplicity theorem is an explicit hypothesis;
the two matrix root calculations are proved in the preceding sources. -/

noncomputable section
open scoped BigOperators TensorProduct

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}

def MatrixActionIrreducible {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U) : Prop :=
  Nontrivial U ∧ ∀ N : Submodule ℂ U,
    (∀ A u, u ∈ N → ρ A u ∈ N) → N = ⊥ ∨ N = ⊤

def MatrixActionHasHighestWeight {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
    (μ : Fin (n + 1) → ℤ) : Prop :=
  ∃ u : U, u ≠ 0 ∧
    (∀ a : Fin (n + 1) → ℂ, ρ (Matrix.diagonal a) u =
      (∑ k, (μ k : ℂ) * a k) • u) ∧
    ∀ i j : Fin (n + 1), i < j → ρ (Matrix.single i j 1) u = 0

def MatrixWeightRootConditions {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (μ τ : Fin (n + 1) → ℤ) (w : W) : Prop :=
  w ≠ 0 ∧
    (∀ a : Fin (n + 1) → ℂ, σ (Matrix.diagonal a) w =
      (∑ k, ((τ k - μ k : ℤ) : ℂ) * a k) • w) ∧
    ∀ a : Fin n, (σ (Matrix.single a.castSucc a.succ 1) ^
      ((μ a.castSucc - μ a.succ).toNat + 1)) w = 0

def matrixTensorOperator {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Module.End ℂ (U ⊗[ℂ] W) :=
  TensorProduct.map (ρ A) LinearMap.id + TensorProduct.map LinearMap.id (σ A)

def matrixTensorLieHom {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (U ⊗[ℂ] W) :=
  letI : LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) U := LieRingModule.compLieHom U ρ
  letI : LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) U := LieModule.compLieHom U ρ
  letI : LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) W := LieModule.compLieHom W σ
  LieModule.toEnd ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (U ⊗[ℂ] W)

theorem matrixTensorLieHom_apply {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixTensorLieHom ρ σ A = matrixTensorOperator ρ σ A := by
  ext u w
  simp [matrixTensorLieHom, matrixTensorOperator, LieModule.toEnd_apply_apply,
    TensorProduct.LieModule.hasBracketAux]
  rfl

structure MatrixTensorIntertwiner {U W T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    extends T →ₗ[ℂ] U ⊗[ℂ] W where
  intertwines : ∀ A t, toLinearMap (τ A t) = matrixTensorOperator ρ σ A (toLinearMap t)

/-- The occurrence consequence of the standard tensor-product multiplicity
formula, for actual finite-dimensional matrix Lie algebra representations.
It is stated as an external input, not asserted as a proved theorem. -/
def MatrixTensorOccurrenceStatement (n : ℕ) : Prop :=
  ∀ {U W T : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
    (σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (μ ν : Fin (n + 1) → ℤ),
    Antitone μ → Antitone ν → MatrixActionIrreducible ρ → MatrixActionIrreducible τ →
      MatrixActionHasHighestWeight ρ μ → MatrixActionHasHighestWeight τ ν →
      ∀ w : W, MatrixWeightRootConditions σ μ ν w →
        ∃ f : MatrixTensorIntertwiner ρ σ τ, f.toLinearMap ≠ 0

theorem MatrixTensorIntertwiner.injective_of_irreducible
    {U W T : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    {ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U}
    {σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W}
    {τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T}
    (f : MatrixTensorIntertwiner ρ σ τ) (hτ : MatrixActionIrreducible τ)
    (hf : f.toLinearMap ≠ 0) : Function.Injective f.toLinearMap := by
  apply LinearMap.ker_eq_bot.mp
  have hker : ∀ A t, t ∈ f.toLinearMap.ker → τ A t ∈ f.toLinearMap.ker := by
    intro A t ht
    change f.toLinearMap (τ A t) = 0
    rw [f.intertwines, show f.toLinearMap t = 0 from ht, map_zero]
  rcases hτ.2 f.toLinearMap.ker hker with h | h
  · exact h
  · exact False.elim (hf (LinearMap.ker_eq_top.mp h))

variable {U T : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ U)
  (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)

theorem raisedPair_tensor_embedding_of_multiplicity
    (hPRV : MatrixTensorOccurrenceStatement n) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (raisedPair μ i j))
    (hρ : MatrixActionIrreducible ρ) (hτ : MatrixActionIrreducible τ)
    (hρweight : MatrixActionHasHighestWeight ρ μ)
    (hτweight : MatrixActionHasHighestWeight τ (raisedPair μ i j)) :
    ∃ f : MatrixTensorIntertwiner ρ symmetricMatrixLieHom τ,
      f.toLinearMap ≠ 0 ∧ Function.Injective f.toLinearMap := by
  have hw : MatrixWeightRootConditions symmetricMatrixLieHom μ (raisedPair μ i j)
      (symmetricRoot i j) := raisedPair_symmetric_pieri_conditions μ hμ i j hij hstrip hdom
  obtain ⟨f, hf⟩ := hPRV ρ symmetricMatrixLieHom τ μ (raisedPair μ i j)
    hμ hdom hρ hτ hρweight hτweight (symmetricRoot i j) hw
  exact ⟨f, hf, f.injective_of_irreducible hτ hf⟩

theorem loweredPair_tensor_embedding_of_multiplicity
    (hPRV : MatrixTensorOccurrenceStatement n) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j) (hstrip : μ j < μ i)
    (hdom : Antitone (loweredPair μ i j))
    (hρ : MatrixActionIrreducible ρ) (hτ : MatrixActionIrreducible τ)
    (hρweight : MatrixActionHasHighestWeight ρ μ)
    (hτweight : MatrixActionHasHighestWeight τ (loweredPair μ i j)) :
    ∃ f : MatrixTensorIntertwiner ρ dualSymmetricMatrixLieHom τ,
      f.toLinearMap ≠ 0 ∧ Function.Injective f.toLinearMap := by
  have hw : MatrixWeightRootConditions dualSymmetricMatrixLieHom μ (loweredPair μ i j)
      (symmetricRoot i j) := by
    simpa only [MatrixWeightRootConditions, DualSymmetricPieriConditions,
      dualSymmetricMatrixLieHom_apply] using
      loweredPair_symmetric_pieri_conditions μ hμ i j hij hstrip hdom
  obtain ⟨f, hf⟩ := hPRV ρ dualSymmetricMatrixLieHom τ μ (loweredPair μ i j)
    hμ hdom hρ hτ hρweight hτweight (symmetricRoot i j) hw
  exact ⟨f, hf, f.injective_of_irreducible hτ hf⟩

theorem raisedPair_tensor_embedding_of_outer_rows
    (hPRV : MatrixTensorOccurrenceStatement n) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (raisedPair μ i j))
    (hρ : MatrixActionIrreducible ρ) (hτ : MatrixActionIrreducible τ)
    (hρweight : MatrixActionHasHighestWeight ρ μ)
    (hτweight : MatrixActionHasHighestWeight τ (raisedPair μ i j)) :
    ∃ f : MatrixTensorIntertwiner ρ symmetricMatrixLieHom τ,
      f.toLinearMap ≠ 0 ∧ Function.Injective f.toLinearMap := by
  have hd := raisedPair_dominant_of_outer_rows μ hμ i j hp hn hrows
  exact raisedPair_tensor_embedding_of_multiplicity ρ τ hPRV μ hμ i j hij
    (raisedPair_changed_rows_strict μ hμ i j hij hp hn hd) hd hρ hτ hρweight hτweight

theorem loweredPair_tensor_embedding_of_outer_rows
    (hPRV : MatrixTensorOccurrenceStatement n) (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (i j : Fin (n + 1)) (hij : i < j)
    (hp : 0 < signedContent μ i) (hn : signedContent μ j < 0)
    (hrows : IsFoldedRowDominant μ (loweredPair μ i j))
    (hρ : MatrixActionIrreducible ρ) (hτ : MatrixActionIrreducible τ)
    (hρweight : MatrixActionHasHighestWeight ρ μ)
    (hτweight : MatrixActionHasHighestWeight τ (loweredPair μ i j)) :
    ∃ f : MatrixTensorIntertwiner ρ dualSymmetricMatrixLieHom τ,
      f.toLinearMap ≠ 0 ∧ Function.Injective f.toLinearMap := by
  have hd := loweredPair_dominant_of_outer_rows μ hμ i j hp hn hrows
  exact loweredPair_tensor_embedding_of_multiplicity ρ τ hPRV μ hμ i j hij
    (loweredPair_changed_rows_strict μ hμ i j hij hp hn hd) hd hρ hτ hρweight hτweight

end ClassicalFPP.SectionFour
