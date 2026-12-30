import ClassicalFPP.SectionFourMatrixHighestCoefficient
import ClassicalFPP.SectionFiveMinusculeQuotient

noncomputable section
open Matrix LieAlgebra LieModule
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "p" => matrixUpperStrictLie (n + 1)
local notation "A" => UniversalEnvelopingAlgebra ℂ p

/-- The simple positive-root powers present the actual contragredient
of a finite-dimensional irreducible highest-weight representation. -/
theorem matrix_positive_dual_presentation
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule M V] [LieModule ℂ M V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ M V]
    (a : Fin (n + 1) → ℝ) (ha : Antitone a) (m : Fin n → ℕ)
    (hm : ∀ i, a i.castSucc - a i.succ = (m i : ℝ))
    (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) :
    ∃ φ : Module.Dual ℂ V, φ v = 1 ∧
      (∀ H : matrixDiagonalLie (n + 1),
        ⁅(H : M), φ⁆ = -matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • φ) ∧
      LieSubmodule.lieSpan ℂ p {φ} = ⊤ ∧
      (letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
       ∃ e : (A ⧸ matrixUpperPowerIdeal n m) ≃ₗ[A] Module.Dual ℂ V,
         e ((matrixUpperPowerIdeal n m).mkQ 1) = φ) := by
  let μ : Fin (n + 1) → ℂ := fun i ↦ (a i : ℂ)
  obtain ⟨φ, hφv, hcartan, hneg, hgen⟩ := matrix_highest_coefficient a ha m hm v hv hD hE
  have hweight (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), φ⁆ = -matrixRowWeight (n + 1) μ H • φ := by
    ext x
    simp only [Module.Dual.lie_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      hcartan, neg_smul, μ]
  refine ⟨φ, hφv, hweight, hgen, ?_⟩
  letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
  letI : IsScalarTower ℂ A (Module.Dual ℂ V) := isScalarTower_asModule ℂ p (Module.Dual ℂ V)
  have hne : φ ≠ 0 := fun hz ↦ zero_ne_one (by simpa only [hz, LinearMap.zero_apply] using hφv)
  have hmc (i : Fin n) : μ i.castSucc - μ i.succ = (m i : ℂ) := by
    simpa only [μ, Complex.ofReal_sub, Complex.ofReal_natCast] using congrArg Complex.ofReal (hm i)
  have hdiag (i : Fin (n + 1)) : ⁅Matrix.single i i (1 : ℂ), φ⁆ = -μ i • φ := by
    simpa only [matrixDiagonalUnit_coe, matrixRowWeight_diagonalUnit] using
      hweight (matrixDiagonalUnit (n + 1) i)
  have hpow (i : Fin n) :
      (toEnd ℂ M (Module.Dual ℂ V) (matrixPositiveSimple n i : M) ^ (m i + 1)) φ = 0 := by
    have ht := TauCeti.isSl2Triple_matrix_single (S := ℂ) i.castSucc i.succ i.castSucc_lt_succ.ne
    have hp : ht.symm.HasPrimitiveVectorWith φ (m i : ℂ) := by
      refine ⟨hne, ?_, ?_⟩
      · rw [neg_lie, sub_lie, hdiag, hdiag, ← sub_smul, ← neg_smul]
        congr 1
        rw [← hmc i]
        ring
      · ext x
        change -φ ⁅Matrix.single i.succ i.castSucc (1 : ℂ), x⁆ = 0
        have he := hneg (matrixNegativeSimple n i) x
        change φ ⁅Matrix.single i.succ i.castSucc (1 : ℂ), x⁆ = 0 at he
        rw [he, neg_zero]
    exact hp.pow_toEnd_f_eq_zero_of_eq_nat rfl
  have hact (X : p) (k : ℕ) :
      (UniversalEnvelopingAlgebra.ι ℂ X : A) ^ k • φ =
        (toEnd ℂ M (Module.Dual ℂ V) (X : M) ^ k) φ := by
    induction k with
    | zero => simp only [pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      simp only [pow_succ', mul_smul, asModule_ι_smul, LieSubalgebra.coe_bracket_of_module,
        Module.End.mul_apply, LieModule.toEnd_apply_apply, ih]
  have hcompat (X : p) (ψ : Module.Dual ℂ V) :
      (UniversalEnvelopingAlgebra.ι ℂ X : A) • ψ = ⁅X, ψ⁆ :=
    asModule_ι_smul ℂ p (Module.Dual ℂ V) X ψ
  have hspan : Submodule.span A {φ} = ⊤ := by
    have he := lieSubmoduleOrderIso_lieSpan hcompat {φ}
    rw [hgen] at he
    exact he.symm.trans (lieSubmoduleOrderIso hcompat).map_top
  obtain ⟨f, hf, hsurj⟩ := ClassicalFPP.SectionFive.exists_cyclic_quotient_surjection
    (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (matrixPositiveSimple n i)) ^ (m i + 1))
    φ (by
      rintro _ ⟨i, rfl⟩
      rw [hact]
      exact hpow i) hspan
  obtain ⟨q, _⟩ := matrix_opposite_power_quotient_equiv m
  obtain ⟨E, _, _⟩ := matrix_lower_power_presentation a ha m hm v hv hD hE
  let L : (A ⧸ matrixUpperPowerIdeal n m) ≃ₗ[ℂ] V := q.symm.trans E
  obtain ⟨e, he⟩ := ClassicalFPP.SectionFive.equiv_dual_of_surjective L f hsurj
  exact ⟨e, (he _).trans hf⟩

end ClassicalFPP.SectionFour
