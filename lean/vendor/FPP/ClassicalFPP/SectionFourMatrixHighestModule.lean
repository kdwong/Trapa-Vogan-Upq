import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixSingularLines
import ClassicalFPP.SectionFourMatrixVermaIrreducible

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

theorem matrix_positive_annihilates_of_units
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    (v : V) (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (X : matrixUpperStrictLie (n + 1)) : ⁅(X : M), v⁆ = 0 := by
  let F : matrixUpperStrictLie (n + 1) →ₗ[ℂ] V :=
    ((toEnd ℂ M V).toLinearMap.flip v).comp (matrixUpperStrictLie (n + 1)).incl.toLinearMap
  have hF : F = 0 := by
    apply (matrixUpperStrictBasis (n + 1)).ext
    intro p
    change ⁅(matrixUpperStrictBasis (n + 1) p : M), v⁆ = 0
    rw [matrixUpperStrictBasis_single]
    exact hE _ _ p.property
  exact LinearMap.congr_fun hF X

theorem matrix_upper_eigen_of_highest
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    (μ : Fin (n + 1) → ℂ) (v : V)
    (hD : ∀ H : matrixDiagonalLie (n + 1), ⁅(H : M), v⁆ = matrixRowWeight (n + 1) μ H • v)
    (hE : ∀ X : matrixUpperStrictLie (n + 1), ⁅(X : M), v⁆ = 0)
    (X : matrixUpperLie (n + 1)) : ⁅(X : M), v⁆ = matrixUpperWeight (n + 1) μ X • v := by
  obtain ⟨D, E, he⟩ := matrixUpper_decompose (n + 1) X
  have hw : matrixUpperWeight (n + 1) μ X = matrixRowWeight (n + 1) μ D := by
    change (∑ i, μ i * X.val i i) = ∑ i, μ i * D.val i i
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrArg (fun A : M ↦ A i i) he
    change X.val i i = D.val i i + E.val i i at hi
    rw [(matrixUpperStrictLie_mem_iff (n + 1) E.val).mp E.property i i le_rfl, add_zero] at hi
    rw [hi]
  rw [he, add_lie, hD, hE, add_zero, hw]

theorem matrix_highest_simple_power_zero
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] (μ : Fin (n + 1) → ℂ) (a : Fin n) (m : ℕ)
    (hm : μ a.castSucc - μ a.succ = (m : ℂ)) (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1), ⁅(H : M), v⁆ = matrixRowWeight (n + 1) μ H • v)
    (hE : ⁅Matrix.single a.castSucc a.succ (1 : ℂ), v⁆ = 0) :
    (toEnd ℂ M V (matrixNegativeSimple n a : M) ^ (m + 1)) v = 0 := by
  have ht := TauCeti.isSl2Triple_matrix_single (S := ℂ) a.castSucc a.succ a.castSucc_lt_succ.ne
  have hdiag (i : Fin (n + 1)) : ⁅Matrix.single i i (1 : ℂ), v⁆ = μ i • v := by
    simpa only [matrixDiagonalUnit_coe, matrixRowWeight_diagonalUnit] using
      hD (matrixDiagonalUnit (n + 1) i)
  have hp : ht.HasPrimitiveVectorWith v (m : ℂ) := by
    refine ⟨hv, ?_, hE⟩
    rw [sub_lie, hdiag, hdiag, ← sub_smul, hm]
  simpa only [matrixNegativeSimple] using hp.pow_toEnd_f_eq_zero_of_eq_nat rfl

def matrixLowerPowerIdeal (n : ℕ) (m : Fin n → ℕ) :
    Submodule (UniversalEnvelopingAlgebra ℂ (matrixLowerStrictLie (n + 1)))
      (UniversalEnvelopingAlgebra ℂ (matrixLowerStrictLie (n + 1))) :=
  Submodule.span _ (Set.range fun a ↦
    (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n a)) ^ (m a + 1))

def matrixUpperPowerIdeal (n : ℕ) (m : Fin n → ℕ) :
    Submodule (UniversalEnvelopingAlgebra ℂ (matrixUpperStrictLie (n + 1)))
      (UniversalEnvelopingAlgebra ℂ (matrixUpperStrictLie (n + 1))) :=
  Submodule.span _ (Set.range fun a ↦
    (UniversalEnvelopingAlgebra.ι ℂ (matrixPositiveSimple n a)) ^ (m a + 1))

/-- The quotient by the simple lowering powers is the actual
finite-dimensional irreducible highest-weight representation. -/
theorem matrix_lower_power_presentation
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (a : Fin (n + 1) → ℝ) (ha : Antitone a) (m : Fin n → ℕ)
    (hm : ∀ i, a i.castSucc - a i.succ = (m i : ℝ))
    (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) :
    let p := matrixLowerStrictLie (n + 1)
    let J := matrixLowerPowerIdeal n m
    ∃ E : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] V,
      E (J.mkQ 1) = v ∧ ∀ (X : p) x,
        E (UniversalEnvelopingAlgebra.ι ℂ X • x) = ⁅(X : M), E x⁆ := by
  intro p J
  let μ : Fin (n + 1) → ℂ := fun i ↦ (a i : ℂ)
  let b := matrixUpperLie (n + 1)
  let d := matrixUpperScalarAction (n + 1) μ
  let v₀ := compactLieInducedGenerator b d 1
  let N : Submodule U (matrixVerma (n + 1) μ) :=
    Submodule.span U (Set.range fun i ↦
      (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n i : M)) ^ (m i + 1) • v₀)
  letI : Module U V := asModule ℂ M V
  letI : IsScalarTower ℂ U V := isScalarTower_asModule ℂ M V
  letI : SMulCommClass U ℂ V :=
    ⟨fun u c x ↦ (representation ℂ M V u).map_smul c x⟩
  haveI : IsSimpleModule U V :=
    (isIrreducible_iff_isSimpleModule (fun X x ↦ asModule_ι_smul ℂ M V X x)).mp inferInstance
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hb (X : b) : ⁅(X : M), v⁆ = matrixUpperWeight (n + 1) μ X • v :=
    matrix_upper_eigen_of_highest μ v hD (matrix_positive_annihilates_of_units v hE) X
  obtain ⟨F, hF, _⟩ := existsUnique_compactLieInduced_lift b d f (by
    intro X c
    change (matrixUpperWeight (n + 1) μ X * c) • v =
      (UniversalEnvelopingAlgebra.ι ℂ (X : M)) • (c • v)
    rw [asModule_ι_smul, lie_smul, hb, smul_smul]
    exact congrArg (fun z : ℂ ↦ z • v) (mul_comm _ _))
  have hFv : F v₀ = v := by simpa only [f, LinearMap.toSpanSingleton_apply, one_smul] using hF 1
  have hmc (i : Fin n) : μ i.castSucc - μ i.succ = (m i : ℂ) := by
    simpa only [μ, Complex.ofReal_sub, Complex.ofReal_natCast] using congrArg Complex.ofReal (hm i)
  have hact (X : M) (k : ℕ) : (UniversalEnvelopingAlgebra.ι ℂ X : U) ^ k • v =
      (toEnd ℂ M V X ^ k) v := by
    induction k with
    | zero => simp only [pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      simp only [pow_succ', mul_smul, asModule_ι_smul, Module.End.mul_apply,
        LieModule.toEnd_apply_apply, ih]
  have hN : N ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change F ((UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n i : M)) ^ (m i + 1) • v₀) = 0
    rw [F.map_smul, hFv, hact]
    exact matrix_highest_simple_power_zero μ i (m i) (hmc i) v hv hD (hE _ _ i.castSucc_lt_succ)
  let G : (matrixVerma (n + 1) μ ⧸ N) →ₗ[U] V := N.liftQ F hN
  have hG : G (N.mkQ v₀) = v := hFv
  have hv₀ : N.mkQ v₀ ≠ 0 := fun hz ↦ hv (by rw [← hG, hz, map_zero])
  letI : FiniteDimensional ℂ (matrixVerma (n + 1) μ ⧸ N) :=
    matrixVerma_quotient_finite μ N (fun i ↦ ⟨m i + 1, Submodule.subset_span ⟨i, rfl⟩⟩)
  letI : IsSimpleModule U (matrixVerma (n + 1) μ ⧸ N) :=
    matrixVerma_quotient_isSimple (n + 1) a ha N hv₀
  have hGne : G ≠ 0 := fun hz ↦ hv (by rw [← hG, hz, LinearMap.zero_apply])
  let e : (matrixVerma (n + 1) μ ⧸ N) ≃ₗ[U] V :=
    LinearEquiv.ofBijective G (LinearMap.bijective_of_ne_zero hGne)
  obtain ⟨B, hB, q, hq, hqact⟩ := matrixVerma_power_quotient_equiv μ m hmc
  let E : (UniversalEnvelopingAlgebra ℂ p ⧸ J) ≃ₗ[ℂ] V := q.trans (e.restrictScalars ℂ)
  refine ⟨E, ?_, ?_⟩
  · change G (q (J.mkQ 1)) = v
    have hq₁ : q (J.mkQ 1) = N.mkQ (B 1) := hq 1
    rw [hq₁, hB, map_one, one_smul]
    exact hG
  · intro X x
    change G (q (UniversalEnvelopingAlgebra.ι ℂ X • x)) = ⁅(X : M), G (q x)⁆
    rw [hqact, G.map_smul]
    have hi := TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ p.incl X
    rw [hi, asModule_ι_smul]
    rfl

end ClassicalFPP.SectionFour
