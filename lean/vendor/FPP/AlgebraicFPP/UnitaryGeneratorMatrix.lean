import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisComplex

/-! The matrix of generators in the original orthonormal basis. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open SpectralPolynomial.MatrixUnit UnitaryBlockDatum Finset Polynomial
variable (C)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "δ" => axisShift p q

def generatorUnit (i j : I) : g := C.lie.symm (Matrix.single i j 1)

@[simp] theorem lie_generatorUnit (i j : I) :
    C.lie (C.generatorUnit i j) = Matrix.single i j 1 := C.lie.apply_symm_apply _

theorem generator_bracket (i j k l : I) :
    ⁅C.generatorUnit i j,C.generatorUnit k l⁆ =
      (if j = k then C.generatorUnit i l else 0) -
        (if i = l then C.generatorUnit k j else 0) := by
  apply (show Function.Injective (fun x ↦ C.lie x) from C.lie.injective)
  change C.lie _ = C.lie _
  rw [C.lie.map_lie,map_sub,lie_generatorUnit,lie_generatorUnit,Ring.lie_def]
  by_cases e : j = k <;> by_cases h : i = l
  · subst k l; simp
  · subst k; simp [h,Ne.symm h]
  · subst l; simp [e]
  simp [e,h,Ne.symm h]

theorem generator_expansion (x : g) :
    x = ∑ i, ∑ j, C.lie x i j • C.generatorUnit i j := by
  apply C.lie.injective
  simp only [map_sum,map_smul,lie_generatorUnit]
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,ite_and]

variable {L : Type} [Ring L] [Algebra ℂ L] (σ : g →ₗ⁅ℂ⁆ L)

def generatorMatrix : Matrix (I) (I) L := fun i j ↦ σ (C.generatorUnit i j)

theorem generator_covariant : Covariant (C.generatorMatrix σ) (C.generatorMatrix σ) := by
  intro i j k l
  have e := σ.map_lie (C.generatorUnit i j) (C.generatorUnit k l)
  rw [C.generator_bracket,map_sub,Ring.lie_def] at e
  unfold generatorMatrix SpectralPolynomial.MatrixUnit.comm
  split_ifs at e ⊢ <;> (try simp only [map_zero] at e) <;> exact e.symm

variable [Algebra ℝ L]

def normalizedMatrix : Matrix (I) (I) L := C.generatorMatrix σ + (-δ) • 1

theorem normalized_covariant :
    Covariant (C.generatorMatrix σ) (C.normalizedMatrix σ) := by
  have hs := scalar_covariant (C.generatorMatrix σ) (-δ)
  rw [Algebra.algebraMap_eq_smul_one] at hs
  exact (C.generator_covariant σ).add hs

/-- The elementary matrices obtained from a real polynomial in the
matrix of universal generators, with the ambient scalar subtracted. -/
def polynomialUnits (P' : ℝ[X]) : Matrix (I) (I) U :=
  letI := Algebra.compHom U (algebraMap ℝ ℂ)
  aeval (C.normalizedMatrix ι₀) P'

theorem polynomialUnits_covariant (P' : ℝ[X]) :
    Covariant (C.generatorMatrix ι₀) (C.polynomialUnits P') := by
  letI := Algebra.compHom U (algebraMap ℝ ℂ)
  exact (C.normalized_covariant ι₀).substitution P'

end UnitaryMatrixCoordinates

end ClassicalFPP
