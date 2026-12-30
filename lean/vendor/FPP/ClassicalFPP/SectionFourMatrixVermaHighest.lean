import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixVermaFinite
import ClassicalFPP.SectionFourMatrixCasimir
import ClassicalFPP.RetainedLieResults

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private local instance : IsLieAbelian (matrixDiagonalLie n) :=
  ⟨fun X Y ↦ Subtype.ext (matrix_lie_eq_zero_of_isDiag X.property Y.property)⟩

def matrixDiagonalHeight : matrixDiagonalLie n :=
  matrixDiagonalParameter n (fun i ↦ -(i.val : ℂ))

@[simp] theorem matrixDiagonalHeight_entry (i : Fin n) :
    (matrixDiagonalHeight n).val i i = -(i.val : ℂ) := by
  simp [matrixDiagonalHeight, matrixDiagonalParameter]

theorem matrixDiagonalDifference_height (i j : Fin n) (hij : i < j) :
    0 < (matrixDiagonalDifference n i j (matrixDiagonalHeight n)).re := by
  rw [matrixDiagonalDifference_apply, matrixDiagonalHeight_entry, matrixDiagonalHeight_entry]
  simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re]
  have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith

/-- Every nonzero finite-dimensional general linear module has an ordinary
diagonal weight vector annihilated by all strictly upper matrix units. -/
theorem matrix_highest_vector_exists {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin n) (Fin n) ℂ) V]
    [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) V]
    [FiniteDimensional ℂ V] [Nontrivial V] :
    ∃ (ξ : Module.Dual ℂ (matrixDiagonalLie n)) (v : V), v ≠ 0 ∧
      (∀ H : matrixDiagonalLie n, ⁅(H : M), v⁆ = ξ H • v) ∧
      ∀ i j : Fin n, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
  obtain ⟨ξ, v, hv, hξ, hpos⟩ := exists_highestWeightVector_positiveRootSubalgebra
    (V := V) (matrixDiagonalLie n) (matrixDiagonalHeight n)
  refine ⟨ξ, v, hv, (LieModule.mem_weightSpace _ _).mp hξ, ?_⟩
  intro i j hij
  apply hpos
  apply LieSubmodule.mem_iSup_of_mem (matrixDiagonalDifference n i j)
  apply LieSubmodule.mem_iSup_of_mem (matrixDiagonalDifference_height n i j hij)
  apply LieModule.weightSpace_le_genWeightSpace
  exact (LieModule.mem_weightSpace _ _).mpr (fun H ↦ matrixDiagonal_lie_single n H i j)

/-- Every occurring ordinary weight of an actual Verma quotient is the
highest weight plus a sum of its negative coordinate roots. -/
theorem matrixVerma_weight_eq_word (μ : Fin n → ℂ)
    (N : Submodule (UniversalEnvelopingAlgebra ℂ M) (matrixVerma n μ))
    (ξ : Module.Dual ℂ (matrixDiagonalLie n)) (x : matrixVerma n μ ⧸ N) (hx : x ≠ 0)
    (hξ : ∀ H : matrixDiagonalLie n,
      (UniversalEnvelopingAlgebra.ι ℂ (H : M)) • x = ξ H • x) :
    ∃ xs : List (MatrixLowerIndex n),
      ξ = matrixRowWeight n μ + (xs.map (matrixLowerWeight n)).sum := by
  let V := matrixVerma n μ ⧸ N
  letI : LieRingModule M V := asLieRingModule ℂ M V
  letI : LieModule ℂ M V := asLieModule ℂ M V
  let v₀ : V := N.mkQ (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ) 1)
  let word (xs : List (MatrixLowerIndex n)) : V :=
    pbwMonomial ℂ M (fun p ↦ (matrixLowerBasis n p : M)) xs • v₀
  let η (xs : List (MatrixLowerIndex n)) :=
    matrixRowWeight n μ + (xs.map (matrixLowerWeight n)).sum
  obtain ⟨hspan, hword⟩ := matrixVerma_quotient_weight_words n μ N
  have heval (xs : List (MatrixLowerIndex n)) (H : matrixDiagonalLie n) :
      ((xs.map (matrixLowerWeight n)).sum) H =
        (xs.map fun p ↦ matrixLowerWeight n p H).sum := by
    induction xs with
    | nil => rfl
    | cons p xs ih => simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih]
  have hw (xs : List (MatrixLowerIndex n)) :
      word xs ∈ LieModule.genWeightSpace V ((η xs : Module.Dual ℂ (matrixDiagonalLie n)) : _ → ℂ) := by
    apply LieModule.weightSpace_le_genWeightSpace
    apply (LieModule.mem_weightSpace _ _).mpr
    intro H
    rw [LieSubalgebra.coe_bracket_of_module,
      asLieRingModule_bracket ℂ M V (H : M) (word xs)]
    simpa only [η, LinearMap.add_apply, heval] using hword xs H
  by_contra hn
  push Not at hn
  let S : LieSubmodule ℂ (matrixDiagonalLie n) V :=
    ⨆ ψ : Module.Dual ℂ (matrixDiagonalLie n), ⨆ (_ : ψ ≠ ξ),
      LieModule.genWeightSpace V (ψ : _ → ℂ)
  have hS : S.toSubmodule = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨xs, rfl⟩
    exact LieSubmodule.mem_iSup_of_mem (η xs)
      (LieSubmodule.mem_iSup_of_mem (Ne.symm (hn xs)) (hw xs))
  have hi : iSupIndep (fun ψ : Module.Dual ℂ (matrixDiagonalLie n) ↦
      LieModule.genWeightSpace V (ψ : _ → ℂ)) :=
    (LieModule.iSupIndep_genWeightSpace ℂ (matrixDiagonalLie n) V).comp DFunLike.coe_injective
  have hd : Disjoint (LieModule.genWeightSpace V (ξ : _ → ℂ)).toSubmodule S.toSubmodule :=
    LieSubmodule.disjoint_toSubmodule.mpr (hi.disjoint_biSup (show ξ ∉ {ψ | ψ ≠ ξ} from by simp))
  have hxξ : x ∈ LieModule.genWeightSpace V (ξ : _ → ℂ) := by
    apply LieModule.weightSpace_le_genWeightSpace
    apply (LieModule.mem_weightSpace _ _).mpr
    intro H
    rw [LieSubalgebra.coe_bracket_of_module, asLieRingModule_bracket ℂ M V (H : M) x]
    exact hξ H
  exact hx (Submodule.disjoint_def.mp hd x hxξ (by rw [hS]; trivial))

end ClassicalFPP.SectionFour
