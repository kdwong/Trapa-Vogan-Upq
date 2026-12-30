import ClassicalFPP.SectionFourMatrixBorel
import ClassicalFPP.RetainedTypeAMatrixCasimirCentral
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance realModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance realScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "M" => Matrix (Fin n) (Fin n) ℂ

def matrixRealAction (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) :
    Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Module.End ℂ V := by
  let F : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] M := (Algebra.ofId ℝ ℂ).mapMatrix
  exact
    { toLinearMap := (ρ.toLinearMap.restrictScalars ℝ).comp F.toLinearMap
      map_lie' := by
        intro X Y
        change ρ (F.toLieHom ⁅X, Y⁆) = ⁅ρ (F.toLieHom X), ρ (F.toLieHom Y)⁆
        rw [F.toLieHom.map_lie, ρ.map_lie] }

theorem matrixRealAction_single (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (i j : Fin n) :
    matrixRealAction ρ (Matrix.single i j (1 : ℝ)) = ρ (Matrix.single i j 1) := by
  change ρ ((Matrix.single i j (1 : ℝ)).map (algebraMap ℝ ℂ)) = _
  congr 1
  ext a b
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> norm_num

/-- The trace Casimir acting in a complex matrix representation. -/
def matrixTraceCasimir (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ρ (Matrix.single i j 1) * ρ (Matrix.single j i 1)

theorem matrixTraceCasimir_eq_real_lift (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) :
    UniversalEnvelopingAlgebra.lift ℝ (matrixRealAction ρ) (typeAMatrixCasimir (Fin n)) =
      matrixTraceCasimir ρ := by
  simp only [typeAMatrixCasimir, matrixTraceCasimir, map_sum, map_mul,
    UniversalEnvelopingAlgebra.lift_ι_apply, matrixRealAction_single]

/-- Centrality follows from the existing real trace Casimir and complex
linearity; no classification of general linear representations is used. -/
theorem matrixTraceCasimir_commutes (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (X : M) :
    ρ X * matrixTraceCasimir ρ = matrixTraceCasimir ρ * ρ X := by
  let φ := UniversalEnvelopingAlgebra.lift ℝ (matrixRealAction ρ)
  have hE (i j : Fin n) : ρ (Matrix.single i j 1) * matrixTraceCasimir ρ =
      matrixTraceCasimir ρ * ρ (Matrix.single i j 1) := by
    have hc := (Subalgebra.mem_center_iff.mp (typeAMatrixCasimir_mem_center (Fin n)))
      (UniversalEnvelopingAlgebra.ι ℝ (Matrix.single i j (1 : ℝ)))
    have he := congrArg φ hc
    simpa only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
      matrixRealAction_single, matrixTraceCasimir_eq_real_lift, φ] using he
  have hX : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hX]
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  simp_rw [hE]

def matrixDualAction (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) :
    M →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
  letI : LieRingModule M V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ M V := LieModule.compLieHom V ρ
  LieModule.toEnd ℂ M (Module.Dual ℂ V)

theorem matrixDualAction_apply (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V)
    (X : M) (φ : Module.Dual ℂ V) (v : V) :
    matrixDualAction ρ X φ v = -φ (ρ X v) := rfl

theorem matrixTraceCasimir_dual_apply (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V)
    (φ : Module.Dual ℂ V) (v : V) :
    matrixTraceCasimir (matrixDualAction ρ) φ v = φ (matrixTraceCasimir ρ v) := by
  simp only [matrixTraceCasimir, LinearMap.sum_apply, Module.End.mul_apply,
    matrixDualAction_apply, map_neg, neg_neg, map_sum]
  exact Finset.sum_comm

def matrixCasimirValue (μ : Fin n → ℂ) : ℂ :=
  (∑ i, μ i ^ 2) + ∑ i, ∑ j with i < j, (μ i - μ j)

/-- The existing trace-Casimir evaluation, applied to the dual module,
gives its scalar on a highest-weight vector. -/
theorem matrixTraceCasimir_highest [FiniteDimensional ℂ V]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (μ : Fin n → ℂ) (v : V)
    (hD : ∀ i, ρ (Matrix.single i i 1) v = μ i • v)
    (hE : ∀ i j, i < j → ρ (Matrix.single i j 1) v = 0) :
    matrixTraceCasimir ρ v = matrixCasimirValue μ • v := by
  let d := matrixRealAction (matrixDualAction ρ)
  let F : Module.Dual ℂ V →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdiag (i : Fin n) (φ : Module.Dual ℂ V) :
      F (d (Matrix.single i i 1) φ) = (-μ i) * F φ := by
    change matrixRealAction (matrixDualAction ρ) (Matrix.single i i 1) φ v = _
    rw [matrixRealAction_single, matrixDualAction_apply, hD]
    simp [F, map_smul]
  have hup (i j : Fin n) (hij : i < j) (φ : Module.Dual ℂ V) :
      F (d (Matrix.single i j 1) φ) = 0 := by
    change matrixRealAction (matrixDualAction ρ) (Matrix.single i j 1) φ v = _
    rw [matrixRealAction_single, matrixDualAction_apply, hE i j hij, map_zero, neg_zero]
  have hcoef : ((∑ i, (-μ i) ^ 2) - ∑ i, ∑ j with i < j, (-μ i - -μ j)) =
      matrixCasimirValue μ := by
    have ht (i j : Fin n) : -μ i - -μ j = -(μ i - μ j) := by ring
    simp_rw [ht, Finset.sum_neg_distrib, neg_sq]
    exact sub_neg_eq_add _ _
  apply (Module.evalEquiv ℂ V).injective
  ext φ
  change φ (matrixTraceCasimir ρ v) = φ (matrixCasimirValue μ • v)
  have he := typeAMatrixCasimir_evaluation d F (fun i ↦ -μ i) hdiag hup φ
  rw [show UniversalEnvelopingAlgebra.lift ℝ d (typeAMatrixCasimir (Fin n)) =
      matrixTraceCasimir (matrixDualAction ρ) from matrixTraceCasimir_eq_real_lift _] at he
  change matrixTraceCasimir (matrixDualAction ρ) φ v = _ at he
  rw [matrixTraceCasimir_dual_apply, hcoef] at he
  simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul] using he

variable [LieRingModule (Matrix (Fin n) (Fin n) ℂ) V]
  [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) V]

def matrixTraceCasimirHom : V →ₗ⁅ℂ,M⁆ V where
  toLinearMap := matrixTraceCasimir (LieModule.toEnd ℂ M V)
  map_lie' := by
    intro X v
    exact LinearMap.congr_fun (matrixTraceCasimir_commutes (LieModule.toEnd ℂ M V) X).symm v

/-- An eigenvalue of the trace Casimir on a cyclic vector is its scalar
on the whole cyclic module. -/
theorem matrixTraceCasimir_eq_scalar_of_cyclic (v : V)
    (hgen : LieSubmodule.lieSpan ℂ M {v} = ⊤) (c : ℂ)
    (hv : matrixTraceCasimir (LieModule.toEnd ℂ M V) v = c • v) :
    ∀ x : V, matrixTraceCasimir (LieModule.toEnd ℂ M V) x = c • x := by
  let F : V →ₗ⁅ℂ,M⁆ V := matrixTraceCasimirHom - c • LieModuleHom.id
  have hK : LieSubmodule.lieSpan ℂ M {v} ≤ F.ker :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (sub_eq_zero.mpr hv))
  rw [hgen] at hK
  intro x
  exact sub_eq_zero.mp (show F x = 0 from hK (by trivial))

end ClassicalFPP.SectionFour
