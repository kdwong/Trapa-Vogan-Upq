import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixVermaHighest
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightLowering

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

/-- The inducing vector remains an eigenvector for the upper Borel
in every quotient of the actual Verma module. -/
theorem matrixVerma_quotient_generator_action (μ : Fin n → ℂ)
    (N : Submodule U (matrixVerma n μ)) (X : matrixUpperLie n) :
    UniversalEnvelopingAlgebra.ι ℂ (X : M) • N.mkQ
      (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ) 1) =
    matrixUpperWeight n μ X • N.mkQ
      (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ) 1) := by
  let G : ℂ →ₗ[ℂ] (matrixVerma n μ ⧸ N) :=
    (N.mkQ.restrictScalars ℂ).comp
      (compactLieInducedGenerator (matrixUpperLie n) (matrixUpperScalarAction n μ))
  have he := congrArg N.mkQ (compactLieInducedGenerator_intertwines
    (matrixUpperLie n) (matrixUpperScalarAction n μ) X 1)
  rw [N.mkQ.map_smul] at he
  change UniversalEnvelopingAlgebra.ι ℂ (X : M) • G 1 = _
  change UniversalEnvelopingAlgebra.ι ℂ (X : M) • G 1 =
    G (matrixUpperWeight n μ X • (1 : ℂ)) at he
  exact he.trans (G.map_smul _ _)

/-- The eigenspace at the highest grading eigenvalue of a Verma
quotient consists precisely of multiples of the inducing vector. -/
theorem matrixVerma_quotient_highest_line (μ : Fin n → ℂ)
    (N : Submodule U (matrixVerma n μ)) :
    let v := N.mkQ (compactLieInducedGenerator (matrixUpperLie n)
      (matrixUpperScalarAction n μ) 1)
    ∀ x : matrixVerma n μ ⧸ N,
      UniversalEnvelopingAlgebra.ι ℂ (matrixDiagonalHeight n : M) • x =
        matrixRowWeight n μ (matrixDiagonalHeight n) • x →
      ∃ c : ℂ, x = c • v := by
  intro v
  let V := matrixVerma n μ ⧸ N
  letI : LieRingModule M V := asLieRingModule ℂ M V
  letI : LieModule ℂ M V := asLieModule ℂ M V
  let H := matrixDiagonalHeight n
  let α (p : MatrixLowerIndex n) : ℂ := -matrixLowerWeight n p H
  have hpos (p : MatrixLowerIndex n) : 0 < (α p).re := by
    change 0 < (-(H.val p.val.1 p.val.1 - H.val p.val.2 p.val.2)).re
    simp only [H, matrixDiagonalHeight_entry, Complex.neg_re, Complex.sub_re,
      Complex.natCast_re]
    have hp : (p.val.2.val : ℝ) < p.val.1.val := by exact_mod_cast p.property
    linarith
  have hn : (matrixLowerStrictLie n).toSubmodule ≤
      ⨆ p : MatrixLowerIndex n, (toEnd ℂ M M (H : M)).eigenspace (-α p) := by
    intro X hX
    let x : matrixLowerStrictLie n := ⟨X, hX⟩
    have he : X = ∑ p, (matrixLowerBasis n).repr x p • (matrixLowerBasis n p : M) := by
      have he := congrArg (matrixLowerStrictLie n).incl.toLinearMap
        ((matrixLowerBasis n).sum_repr x)
      simpa only [map_sum, map_smul, LieHom.coe_toLinearMap,
        LieSubalgebra.coe_incl] using he.symm
    rw [he]
    apply Submodule.sum_mem
    intro p _
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem p
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [LieModule.toEnd_apply_apply, α, neg_neg] using matrixLowerBasis_weight n p H
  have hcompat (X : M) (x : V) : UniversalEnvelopingAlgebra.ι ℂ X • x = ⁅X, x⁆ :=
    (asLieRingModule_bracket ℂ M V X x).symm
  let e := lieSubmoduleOrderIso hcompat
  have hgen : LieSubmodule.lieSpan ℂ M ({v} : Set V) = ⊤ := by
    apply e.injective
    have he := lieSubmoduleOrderIso_lieSpan hcompat ({v} : Set V)
    rw [lieInduced_quotient_span_singleton (matrixUpperLie n) (matrixUpperScalarAction n μ) N] at he
    exact he.trans e.map_top.symm
  have hv : ⁅(H : M), v⁆ = matrixRowWeight n μ H • v := by
    rw [asLieRingModule_bracket ℂ M V (H : M) v]
    obtain ⟨_, hw⟩ := matrixVerma_quotient_weight_words n μ N
    simpa only [List.map_nil, List.sum_nil, add_zero, pbwMonomial,
      List.prod_nil, one_smul] using hw [] H
  have hbv (Y : M) (hY : Y ∈ matrixUpperLie n) : ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
    refine ⟨matrixUpperWeight n μ ⟨Y, hY⟩, ?_⟩
    rw [asLieRingModule_bracket ℂ M V Y v]
    exact matrixVerma_quotient_generator_action n μ N ⟨Y, hY⟩
  have hline := eigenspace_inf_lieSpan_eq_span_singleton_of_negative_generation
    (matrixLowerStrictLie n) (matrixUpperLie n) (matrix_triangular_isCompl n).sup_eq_top
    (H : M) α hpos hn (matrixRowWeight n μ H) v hv hbv
  rw [hgen, LieSubmodule.top_toSubmodule, inf_top_eq] at hline
  intro x hx
  have hm : x ∈ (toEnd ℂ M V (H : M)).eigenspace (matrixRowWeight n μ H) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : M), x⁆ = matrixRowWeight n μ H • x
    rw [asLieRingModule_bracket ℂ M V (H : M) x]
    exact hx
  rw [hline] at hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨c, hc.symm⟩

end ClassicalFPP.SectionFour
