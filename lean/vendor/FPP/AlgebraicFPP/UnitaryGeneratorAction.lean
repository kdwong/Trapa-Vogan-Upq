import AlgebraicFPP.UnitaryGeneratorMatrix

/-! Evaluation of the universal polynomial on a complex representation. -/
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

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  [Module ℝ Y] [IsScalarTower ℝ ℂ Y] [SMulCommClass ℂ ℝ Y]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y)
local notation "σ" => UniversalEnvelopingAlgebra.lift ℂ ρ

theorem polynomialUnits_action (P' : ℝ[X]) (i j : I) :
    σ (C.polynomialUnits P' i j) = aeval (C.normalizedMatrix ρ) P' i j := by
  letI := Algebra.compHom U (algebraMap ℝ ℂ)
  letI : IsScalarTower ℝ ℂ U := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower ℝ ℂ (Module.End ℂ Y) := IsScalarTower.of_algebraMap_smul
    fun c x ↦ LinearMap.ext fun v ↦ IsScalarTower.algebraMap_smul ℂ c (x v)
  let φ : U →ₐ[ℝ] Module.End ℂ Y := (σ).restrictScalars ℝ
  have h : C.normalizedMatrix ρ = (C.normalizedMatrix ι₀).map φ := by
    refine Matrix.ext fun a b ↦ ?_
    have he : φ (ι₀ (C.generatorUnit a b)) = ρ (C.generatorUnit a b) := by
      change σ (ι₀ _) = _
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    simp only [normalizedMatrix,generatorMatrix,Matrix.map_apply,Matrix.add_apply,map_add,
      he,Matrix.smul_apply,Matrix.one_apply,map_smul]
    split <;> simp
  rw [h,aeval_map]
  rfl

/-- The universal element on two specified rows, in the order in
which the two operators act on a vector. -/
def rowProduct (S T : Finset (I)) (P' : ℝ[X]) : U :=
  ∑ i ∈ S, ∑ j ∈ T, C.polynomialUnits P' i j * C.polynomialUnits P' j i

theorem rowProduct_action (S T : Finset (I)) (P' : ℝ[X]) :
    σ (C.rowProduct S T P') = contraction (C.normalizedMatrix ρ) S T P' P' := by
  simp only [rowProduct,contraction,map_sum,map_mul,C.polynomialUnits_action ρ]

end UnitaryMatrixCoordinates

end ClassicalFPP
