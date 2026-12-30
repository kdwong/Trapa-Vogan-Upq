import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixSimpleComplement
import ClassicalFPP.SectionFiveInducedLine
import ClassicalFPP.SectionFiveVermaRootRelations

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The standard rank-one singular-vector theorem applies to each
coordinate simple root of the full general linear algebra. -/
theorem matrix_simple_power_singular
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V]
    [IsScalarTower ℂ U V] [SMulCommClass U ℂ V]
    (a : Fin n) (m : ℕ) (v : V)
    (hH : (ι (Matrix.single a.castSucc a.castSucc (1 : ℂ) -
      Matrix.single a.succ a.succ 1) : U) • v = (m : ℂ) • v)
    (hpos : ∀ X : matrixUpperStrictLie (n + 1), (ι (X : M) : U) • v = 0) :
    ∀ X : matrixUpperStrictLie (n + 1), (ι (X : M) : U) •
      ((ι (matrixNegativeSimple n a : M) : U) ^ (m + 1) • v) = 0 := by
  have ht := TauCeti.isSl2Triple_matrix_single (S := ℂ) a.castSucc a.succ a.castSucc_lt_succ.ne
  have hHF : ⁅(Matrix.single a.castSucc a.castSucc (1 : ℂ) -
      Matrix.single a.succ a.succ 1 : M), (matrixNegativeSimple n a : M)⁆ =
      (-2 : ℂ) • (matrixNegativeSimple n a : M) := by
    simpa only [matrixNegativeSimple, neg_smul] using (IsSl2Triple.lie_lie_smul_f ℂ ht)
  exact enveloping_pow_smul_singular_of_rankOne (matrixUpperStrictLie (n + 1))
    (matrixPositiveSimple n a) (matrixNegativeSimple n a : M) _ ht.lie_e_f
    hHF (matrixUpperExceptSimple n a) (matrixUpperExceptSimple_le n a)
    (matrixUpperExceptSimple_span n a) (matrixUpperExceptSimple_lie n a) m v hH hpos

/-- The simple lowering power spans a Borel-stable line at its
prescribed integral coroot value. -/
theorem matrix_simple_power_borel_stable
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V]
    [IsScalarTower ℂ U V] [SMulCommClass U ℂ V]
    (μ : Fin (n + 1) → ℂ) (a : Fin n) (m : ℕ)
    (hm : μ a.castSucc - μ a.succ = (m : ℂ)) (v : V)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      (ι (H : M) : U) • v = matrixRowWeight (n + 1) μ H • v)
    (hpos : ∀ X : matrixUpperStrictLie (n + 1), (ι (X : M) : U) • v = 0)
    (X : matrixUpperLie (n + 1)) :
    ∃ c : ℂ, (ι (X : M) : U) •
        ((ι (matrixNegativeSimple n a : M) : U) ^ (m + 1) • v) =
      c • ((ι (matrixNegativeSimple n a : M) : U) ^ (m + 1) • v) := by
  have hdiag (i : Fin (n + 1)) : (ι (Matrix.single i i (1 : ℂ)) : U) • v = μ i • v := by
    simpa only [matrixDiagonalUnit_coe, matrixRowWeight_diagonalUnit] using
      hD (matrixDiagonalUnit (n + 1) i)
  have hH : (ι (Matrix.single a.castSucc a.castSucc (1 : ℂ) -
      Matrix.single a.succ a.succ 1) : U) • v = (m : ℂ) • v := by
    rw [map_sub, sub_smul, hdiag, hdiag, ← sub_smul, hm]
  have hsing := matrix_simple_power_singular a m v hH hpos
  obtain ⟨D, E, hX⟩ := matrixUpper_decompose (n + 1) X
  let c := matrixRowWeight (n + 1) μ D +
    ((m + 1 : ℕ) : ℂ) * matrixDiagonalDifference (n + 1) a.succ a.castSucc D
  refine ⟨c, ?_⟩
  rw [hX, map_add, add_smul, hsing E, add_zero]
  have hw := enveloping_word_smul_eigenvalue (D : M)
    (fun _ : Unit ↦ (matrixNegativeSimple n a : M)) v (matrixRowWeight (n + 1) μ D)
    (fun _ ↦ matrixDiagonalDifference (n + 1) a.succ a.castSucc D) (hD D)
    (fun _ ↦ matrixDiagonal_lie_single (n + 1) D a.succ a.castSucc)
    (List.replicate (m + 1) ())
  simpa only [pbwMonomial, List.map_replicate, List.prod_replicate,
    List.sum_replicate, nsmul_eq_mul] using hw

theorem matrixVerma_simple_power_borel_stable
    (μ : Fin (n + 1) → ℂ) (m : Fin n → ℕ)
    (hm : ∀ a, μ a.castSucc - μ a.succ = (m a : ℂ))
    (a : Fin n) (X : matrixUpperLie (n + 1)) :
    ∃ c : ℂ, (ι (X : M) : U) •
      ((ι (matrixNegativeSimple n a : M) : U) ^ (m a + 1) •
        compactLieInducedGenerator (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ) 1) =
      c • ((ι (matrixNegativeSimple n a : M) : U) ^ (m a + 1) •
        compactLieInducedGenerator (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ) 1) := by
  apply matrix_simple_power_borel_stable μ a (m a) (hm a) _ ?_ ?_ X
  · intro H
    have he := ClassicalFPP.SectionFive.induced_generator_action
      (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ)
      ((matrixDiagonalLie (n + 1)).inclusion (matrixDiagonal_le_upper (n + 1)) H)
    rw [matrixUpperScalarAction_diagonal] at he
    exact he
  · intro E
    let E' : matrixUpperLie (n + 1) := ⟨E.val, matrixUpperStrict_le_upper (n + 1) E.property⟩
    have hz : matrixUpperWeight (n + 1) μ E' = 0 := by
      change (∑ i, μ i * E.val i i) = 0
      apply Finset.sum_eq_zero
      intro i _
      rw [(matrixUpperStrictLie_mem_iff (n + 1) E.val).mp E.property i i le_rfl, mul_zero]
    have he := ClassicalFPP.SectionFive.induced_generator_action
      (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ) E'
    have hd : matrixUpperScalarAction (n + 1) μ E' 1 = 0 := by
      change matrixUpperWeight (n + 1) μ E' • (1 : ℂ) = 0
      rw [hz, zero_smul]
    rw [hd, zero_smul] at he
    exact he

theorem matrixVerma_power_quotient_equiv
    (μ : Fin (n + 1) → ℂ) (m : Fin n → ℕ)
    (hm : ∀ a, μ a.castSucc - μ a.succ = (m a : ℂ)) :
    let p := matrixLowerStrictLie (n + 1)
    let v := compactLieInducedGenerator (matrixUpperLie (n + 1)) (matrixUpperScalarAction (n + 1) μ) 1
    let J := Submodule.span (UniversalEnvelopingAlgebra ℂ p)
      (Set.range fun a ↦ (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n a)) ^ (m a + 1))
    let N := Submodule.span U
      (Set.range fun a ↦ (ι (matrixNegativeSimple n a : M)) ^ (m a + 1) • v)
    ∃ E : UniversalEnvelopingAlgebra ℂ p ≃ₗ[ℂ] matrixVerma (n + 1) μ,
      (∀ u, E u = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl u • v) ∧
      ∃ q : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] (matrixVerma (n + 1) μ ⧸ N),
        (∀ u, q (J.mkQ u) = N.mkQ (E u)) ∧
        ∀ a x, q (a • x) = TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl a • q x := by
  intro p v J N
  obtain ⟨E, hE⟩ := ClassicalFPP.SectionFive.exists_enveloping_induced_equiv
    (matrixUpperLie (n + 1)) p (matrix_triangular_isCompl (n + 1))
    (matrixUpperScalarAction (n + 1) μ)
  have hEr (a : Fin n) : E ((UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n a)) ^ (m a + 1)) =
      (ι (matrixNegativeSimple n a : M)) ^ (m a + 1) • v := by
    rw [hE, map_pow]
    have hi : TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl
        (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n a)) =
        ι (matrixNegativeSimple n a : M) :=
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ p.incl (matrixNegativeSimple n a)
    rw [hi]
  exact ⟨E, hE, ClassicalFPP.SectionFive.exists_pbw_relation_quotient_equiv_of_image
    (matrixUpperLie (n + 1)) p (matrix_triangular_isCompl (n + 1))
    (matrixUpperScalarAction (n + 1) μ) E hE _ _ hEr
    (matrixVerma_simple_power_borel_stable μ m hm)⟩

end ClassicalFPP.SectionFour
