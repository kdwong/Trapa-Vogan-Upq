import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixHighestComparison
import ClassicalFPP.SectionFourMatrixHighestLine
import Mathlib.RingTheory.SimpleModule.Basic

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
local notation "U" => UniversalEnvelopingAlgebra ℂ M

private local instance quotientLieRing (μ : Fin n → ℂ)
    (N : Submodule U (matrixVerma n μ)) : LieRingModule M (matrixVerma n μ ⧸ N) :=
  asLieRingModule ℂ M _
private local instance quotientLie (μ : Fin n → ℂ)
    (N : Submodule U (matrixVerma n μ)) : LieModule ℂ M (matrixVerma n μ ⧸ N) :=
  asLieModule ℂ M _

theorem matrixVerma_quotient_lie_cyclic (μ : Fin n → ℂ)
    (N : Submodule U (matrixVerma n μ)) :
    LieSubmodule.lieSpan ℂ M {N.mkQ (compactLieInducedGenerator
      (matrixUpperLie n) (matrixUpperScalarAction n μ) 1)} = ⊤ := by
  let V := matrixVerma n μ ⧸ N
  have hcompat (X : M) (x : V) : UniversalEnvelopingAlgebra.ι ℂ X • x = ⁅X, x⁆ :=
    (asLieRingModule_bracket ℂ M V X x).symm
  let e := lieSubmoduleOrderIso hcompat
  apply e.injective
  have he := lieSubmoduleOrderIso_lieSpan hcompat
    {N.mkQ (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ) 1)}
  rw [lieInduced_quotient_span_singleton (matrixUpperLie n) (matrixUpperScalarAction n μ) N] at he
  exact he.trans e.map_top.symm

theorem matrixVerma_quotient_generator_highest (μ : Fin n → ℂ)
    (N : Submodule U (matrixVerma n μ)) :
    let v := N.mkQ (compactLieInducedGenerator (matrixUpperLie n)
      (matrixUpperScalarAction n μ) 1)
    (∀ H : matrixDiagonalLie n, ⁅(H : M), v⁆ = matrixRowWeight n μ H • v) ∧
      ∀ i j : Fin n, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0 := by
  intro v
  constructor
  · intro H
    rw [asLieRingModule_bracket ℂ M (matrixVerma n μ ⧸ N) (H : M) v]
    obtain ⟨_, hw⟩ := matrixVerma_quotient_weight_words n μ N
    simpa only [List.map_nil, List.sum_nil, add_zero, pbwMonomial_nil, one_smul] using hw [] H
  · intro i j hij
    have hmem : Matrix.single i j (1 : ℂ) ∈ matrixUpperLie n := by
      intro k l hlk
      change (if i = k ∧ j = l then (1 : ℂ) else 0) = 0
      apply if_neg
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hij.le) hlk
    have hz : matrixUpperWeight n μ ⟨Matrix.single i j 1, hmem⟩ = 0 := by
      change (∑ k, μ k * (Matrix.single i j (1 : ℂ)) k k) = 0
      apply Finset.sum_eq_zero
      intro k _
      rw [Matrix.single_apply]
      split_ifs with h
      · exact False.elim (hij.ne (h.1.trans h.2.symm))
      · exact mul_zero _
    rw [asLieRingModule_bracket ℂ M (matrixVerma n μ ⧸ N) _ v]
    have he := matrixVerma_quotient_generator_action n μ N ⟨Matrix.single i j 1, hmem⟩
    rw [hz, zero_smul] at he
    exact he

/-- In a finite Verma quotient with its highest Casimir scalar, every
ordinary highest vector has the original dominant real highest weight. -/
theorem matrixVerma_highest_weight_eq (a : Fin n → ℝ) (ha : Antitone a)
    (N : Submodule U (matrixVerma n (fun i ↦ (a i : ℂ))))
    [FiniteDimensional ℂ (matrixVerma n (fun i ↦ (a i : ℂ)) ⧸ N)]
    (hC : ∀ y : matrixVerma n (fun i ↦ (a i : ℂ)) ⧸ N,
      matrixTraceCasimir (toEnd ℂ M _) y =
        matrixCasimirValue (fun i ↦ (a i : ℂ)) • y)
    (ξ : Module.Dual ℂ (matrixDiagonalLie n))
    (x : matrixVerma n (fun i ↦ (a i : ℂ)) ⧸ N) (hx : x ≠ 0)
    (hξ : ∀ H : matrixDiagonalLie n, ⁅(H : M), x⁆ = ξ H • x)
    (hpos : ∀ i j : Fin n, i < j → ⁅Matrix.single i j (1 : ℂ), x⁆ = 0) :
    ξ = matrixRowWeight n (fun i ↦ (a i : ℂ)) := by
  let V := matrixVerma n (fun i ↦ (a i : ℂ)) ⧸ N
  obtain ⟨xs, hxs⟩ := matrixVerma_weight_eq_word n (fun i ↦ (a i : ℂ)) N ξ x hx
    (fun H ↦ (asLieRingModule_bracket ℂ M V (H : M) x).symm.trans (hξ H))
  obtain ⟨b, hrow, hroot⟩ := matrix_realRow_of_negative_root_word n a ξ xs hxs
  have hb : Antitone b := by
    have he := matrix_highest_realRow_antitone n ξ x hx hξ hpos
    rw [hrow] at he
    simpa only [matrixRowWeight_diagonalUnit, Complex.ofReal_re] using he
  have hdiag (i : Fin n) : toEnd ℂ M V (Matrix.single i i 1) x = (b i : ℂ) • x := by
    have he := hξ (matrixDiagonalUnit n i)
    rw [matrixDiagonalUnit_coe, hrow, matrixRowWeight_diagonalUnit] at he
    exact he
  have heval := matrixTraceCasimir_highest (toEnd ℂ M V) (fun i ↦ (b i : ℂ)) x
    hdiag hpos
  have he : matrixCasimirValue (fun i ↦ (a i : ℂ)) =
      matrixCasimirValue (fun i ↦ (b i : ℂ)) := by
    have hs : (matrixCasimirValue (fun i ↦ (a i : ℂ)) -
        matrixCasimirValue (fun i ↦ (b i : ℂ))) • x = 0 := by
      rw [sub_smul, ← hC x, heval, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hx)
  have hab := matrixCasimirValue_eq_of_dominant_root_sum a b ha hb xs hroot he
  simpa only [hab] using hrow

/-- Every nonzero finite-dimensional quotient of a general linear Verma
module with dominant real highest row is irreducible. -/
theorem matrixVerma_quotient_isSimple (a : Fin n → ℝ) (ha : Antitone a)
    (N : Submodule U (matrixVerma n (fun i ↦ (a i : ℂ))))
    [FiniteDimensional ℂ (matrixVerma n (fun i ↦ (a i : ℂ)) ⧸ N)]
    (hv : N.mkQ (compactLieInducedGenerator (matrixUpperLie n)
      (matrixUpperScalarAction n (fun i ↦ (a i : ℂ))) 1) ≠ 0) :
    IsSimpleModule U (matrixVerma n (fun i ↦ (a i : ℂ)) ⧸ N) := by
  let μ : Fin n → ℂ := fun i ↦ (a i : ℂ)
  let V := matrixVerma n μ ⧸ N
  let v : V := N.mkQ (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ) 1)
  letI : Nontrivial V := nontrivial_of_ne v 0 hv
  obtain ⟨hvc, hvp⟩ := matrixVerma_quotient_generator_highest n μ N
  have hdiag (i : Fin n) : toEnd ℂ M V (Matrix.single i i 1) v = μ i • v := by
    have he := hvc (matrixDiagonalUnit n i)
    rw [matrixDiagonalUnit_coe, matrixRowWeight_diagonalUnit] at he
    exact he
  have hC : ∀ y : V, matrixTraceCasimir (toEnd ℂ M V) y = matrixCasimirValue μ • y :=
    matrixTraceCasimir_eq_scalar_of_cyclic v (matrixVerma_quotient_lie_cyclic n μ N) _
      (matrixTraceCasimir_highest (toEnd ℂ M V) μ v hdiag hvp)
  apply (isSimpleModule_iff U V).mpr
  refine ⟨fun S ↦ or_iff_not_imp_left.mpr fun hS ↦ ?_⟩
  letI : Nontrivial S := S.nontrivial_iff_ne_bot.mpr hS
  letI : FiniteDimensional ℂ S := Module.Finite.of_injective
    (S.subtype.restrictScalars ℂ) Subtype.val_injective
  letI : LieRingModule M S := asLieRingModule ℂ M S
  letI : LieModule ℂ M S := asLieModule ℂ M S
  obtain ⟨ξ, u, hu, huc, hup⟩ := matrix_highest_vector_exists n (V := S)
  have hune : (u : V) ≠ 0 := fun hz ↦ hu (Subtype.ext hz)
  have huc' (H : matrixDiagonalLie n) : ⁅(H : M), (u : V)⁆ = ξ H • (u : V) :=
    congrArg (fun y : S ↦ (y : V)) (huc H)
  have hup' (i j : Fin n) (hij : i < j) : ⁅Matrix.single i j (1 : ℂ), (u : V)⁆ = 0 :=
    congrArg (fun y : S ↦ (y : V)) (hup i j hij)
  have hξ := matrixVerma_highest_weight_eq n a ha N hC ξ (u : V) hune huc' hup'
  obtain ⟨c, hc⟩ := matrixVerma_quotient_highest_line n μ N (u : V) (by
    rw [← asLieRingModule_bracket ℂ M V (matrixDiagonalHeight n : M) (u : V),
      huc', hξ])
  have hcne : c ≠ 0 := fun hz ↦ hune (by simpa only [hz, zero_smul] using hc)
  have hvS : v ∈ S := by
    have hm := (S.restrictScalars ℂ).smul_mem c⁻¹ u.property
    change c⁻¹ • (u : V) ∈ S at hm
    rw [hc, smul_smul, inv_mul_cancel₀ hcne, one_smul] at hm
    exact hm
  apply top_unique
  rw [← lieInduced_quotient_span_singleton (matrixUpperLie n) (matrixUpperScalarAction n μ) N]
  exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvS)

end ClassicalFPP.SectionFour
