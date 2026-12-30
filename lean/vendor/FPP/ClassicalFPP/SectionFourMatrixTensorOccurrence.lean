import ClassicalFPP.SectionFourMatrixHighestCoefficient
import ClassicalFPP.SectionFourMatrixDualPresentation
import ClassicalFPP.SectionFourMatrixHighestIntertwiner
import ClassicalFPP.SectionFourPieriOccurrence
import ClassicalFPP.SectionFiveTensorHighest

/-! Actual highest tensors from the positive-root presentation of the
contragredient representation. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "p" => matrixUpperStrictLie (n + 1)
local notation "A" => UniversalEnvelopingAlgebra ℂ p

/-- The defining simple positive powers give a covariant map from the
actual cyclic dual and hence a nonzero highest tensor. -/
theorem exists_matrix_tensor_highest_of_dual_presentation
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule M V] [LieModule ℂ M V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule M W] [LieModule ℂ M W]
    (μ ν : Fin (n + 1) → ℤ) (φ₀ : Module.Dual ℂ V)
    (hφ : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), φ₀⁆ = -matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • φ₀)
    (hgen : LieSubmodule.lieSpan ℂ p {φ₀} = ⊤)
    (e : letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
      (A ⧸ matrixUpperPowerIdeal n (fun i ↦ (μ i.castSucc - μ i.succ).toNat)) ≃ₗ[A]
        Module.Dual ℂ V)
    (he : e ((matrixUpperPowerIdeal n (fun i ↦ (μ i.castSucc - μ i.succ).toNat)).mkQ 1) = φ₀)
    (w : W) (hw : MatrixWeightRootConditions (toEnd ℂ M W) μ ν w) :
    ∃ t : V ⊗[ℂ] W, IsHighestWeightVector (matrixDiagonalLie (n + 1)) p
      (matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ))) t := by
  let m : Fin n → ℕ := fun i ↦ (μ i.castSucc - μ i.succ).toNat
  let J := matrixUpperPowerIdeal n m
  letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
  letI : IsScalarTower ℂ A (Module.Dual ℂ V) := isScalarTower_asModule ℂ p (Module.Dual ℂ V)
  letI : Module A W := asModule ℂ p W
  letI : IsScalarTower ℂ A W := isScalarTower_asModule ℂ p W
  let F := LinearMap.toSpanSingleton A W w
  have hact (X : p) (k : ℕ) :
      (UniversalEnvelopingAlgebra.ι ℂ X : A) ^ k • w =
        (toEnd ℂ M W (X : M) ^ k) w := by
    induction k with
    | zero => simp only [pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      simp only [pow_succ', mul_smul, asModule_ι_smul, LieSubalgebra.coe_bracket_of_module,
        Module.End.mul_apply, LieModule.toEnd_apply_apply, ih]
  have hJ : J ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (UniversalEnvelopingAlgebra.ι ℂ (matrixPositiveSimple n i) : A) ^ (m i + 1) • w = 0
    rw [hact]
    exact hw.2.2 i
  let a : (A ⧸ J) →ₗ[A] W := J.liftQ F hJ
  have ha : a (J.mkQ 1) = w := by
    change (1 : A) • w = w
    exact one_smul A w
  let L : Module.Dual ℂ V →ₗ[A] W := a.comp e.symm.toLinearMap
  let f : Module.Dual ℂ V →ₗ[ℂ] W := L.restrictScalars ℂ
  have hfl : f φ₀ = w := by
    change a (e.symm φ₀) = w
    rw [← he, e.symm_apply_apply]
    exact ha
  have hcov (X : M) (hX : X ∈ p) (φ : Module.Dual ℂ V) :
      ⁅X, f φ⁆ = f ⁅X, φ⁆ := by
    calc
      ⁅X, f φ⁆ = (UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : p) : A) • L φ := by
        rw [asModule_ι_smul, LieSubalgebra.coe_bracket_of_module]
        rfl
      _ = L ((UniversalEnvelopingAlgebra.ι ℂ (⟨X, hX⟩ : p) : A) • φ) := (L.map_smul _ _).symm
      _ = f ⁅X, φ⁆ := by rw [asModule_ι_smul, LieSubalgebra.coe_bracket_of_module]; rfl
  have hweight (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), f φ₀⁆ =
        matrixRowWeight (n + 1) (fun i ↦ ((ν i - μ i : ℤ) : ℂ)) H • f φ₀ := by
    rw [hfl]
    have h := hw.2.1 H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  obtain ⟨t, ht⟩ := ClassicalFPP.SectionFive.exists_tensor_highestWeight_of_cyclic_dual_map
    (g := M) («M» := V) (E := W) (matrixDiagonalLie (n + 1)) p
    (-matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)))
    (matrixRowWeight (n + 1) (fun i ↦ ((ν i - μ i : ℤ) : ℂ))) φ₀ hgen
    (fun H X hX ↦ matrixDiagonal_normalizes_upper (n + 1) H ⟨X, hX⟩)
    f (by rw [hfl]; exact hw.1) hcov
    (fun H ↦ by simpa only [LinearMap.neg_apply] using hφ H) hweight
  have hrow :
      matrixRowWeight (n + 1) (fun i ↦ ((ν i - μ i : ℤ) : ℂ)) -
        (-matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ))) =
      matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) := by
    ext H
    change (∑ i, ((ν i - μ i : ℤ) : ℂ) * H.val i i) -
      -(∑ i, (μ i : ℂ) * H.val i i) = ∑ i, (ν i : ℂ) * H.val i i
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  exact ⟨t, hrow ▸ ht⟩

/-- The positive dual presentation is proved for the given irreducible
module, so the tensor conclusion requires only the explicit root conditions. -/
theorem exists_matrix_tensor_highest_of_rootconditions
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule M V] [LieModule ℂ M V] [LieModule.IsIrreducible ℂ M V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule M W] [LieModule ℂ M W]
    (μ ν : Fin (n + 1) → ℤ) (hμ : Antitone μ)
    (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (w : W) (hw : MatrixWeightRootConditions (toEnd ℂ M W) μ ν w) :
    ∃ t : V ⊗[ℂ] W, IsHighestWeightVector (matrixDiagonalLie (n + 1)) p
      (matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ))) t := by
  let a : Fin (n + 1) → ℝ := fun i ↦ (μ i : ℝ)
  let m : Fin n → ℕ := fun i ↦ (μ i.castSucc - μ i.succ).toNat
  have ha : Antitone a := by
    intro i j hij
    change (μ j : ℝ) ≤ (μ i : ℝ)
    exact_mod_cast hμ hij
  have hm (i : Fin n) : a i.castSucc - a i.succ = (m i : ℝ) := by
    have hnonneg : 0 ≤ μ i.castSucc - μ i.succ := sub_nonneg.mpr (hμ i.castSucc_lt_succ.le)
    have he : μ i.castSucc - μ i.succ = (m i : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
    change (μ i.castSucc : ℝ) - (μ i.succ : ℝ) = (m i : ℝ)
    exact_mod_cast he
  have hDa (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • v := by
    simpa only [a, Complex.ofReal_intCast] using hD H
  obtain ⟨φ₀, _, hφ, hgen, hpres⟩ := matrix_positive_dual_presentation a ha m hm v hv hDa hE
  letI : Module A (Module.Dual ℂ V) := asModule ℂ p (Module.Dual ℂ V)
  obtain ⟨e, he⟩ := hpres
  apply exists_matrix_tensor_highest_of_dual_presentation μ ν φ₀ _ hgen e he w hw
  intro H
  simpa only [a, Complex.ofReal_intCast] using hφ H

/-- Irreducibility expressed through invariant vector subspaces is
irreducibility of the actual differentiated Lie module. -/
theorem matrixActionIrreducible_lie
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V) (hρ : MatrixActionIrreducible ρ) :
    letI : LieRingModule M V := LieRingModule.compLieHom V ρ
    letI : LieModule ℂ M V := LieModule.compLieHom V ρ
    LieModule.IsIrreducible ℂ M V := by
  letI : LieRingModule M V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ M V := LieModule.compLieHom V ρ
  letI : Nontrivial V := hρ.1
  apply LieModule.IsIrreducible.mk
  intro N hN
  rcases hρ.2 N.toSubmodule (fun X v hv ↦ N.lie_mem hv) with hb | ht
  · exact False.elim (hN (LieSubmodule.toSubmodule_injective hb))
  · exact LieSubmodule.toSubmodule_injective ht

/-- Lie irreducibility gives the invariant-subspace condition used by the
matrix tensor-occurrence theorem. -/
theorem matrixActionIrreducible_of_lie
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : M →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hρ : letI : LieRingModule M V := LieRingModule.compLieHom V ρ
      letI : LieModule ℂ M V := LieModule.compLieHom V ρ
      LieModule.IsIrreducible ℂ M V) : MatrixActionIrreducible ρ := by
  letI : LieRingModule M V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ M V := LieModule.compLieHom V ρ
  letI : LieModule.IsIrreducible ℂ M V := hρ
  refine ⟨LieModule.nontrivial_of_isIrreducible ℂ M V, ?_⟩
  intro N hN
  let S : LieSubmodule ℂ M V :=
    { N with
      lie_mem := by
        intro X v hv
        exact hN X v hv }
  rcases eq_bot_or_eq_top S with hb | ht
  · exact Or.inl (congrArg LieSubmodule.toSubmodule hb)
  · exact Or.inr (congrArg LieSubmodule.toSubmodule ht)

/-- The full matrix tensor occurrence follows from the proved positive
dual presentation and the actual highest-vector comparison. -/
theorem matrix_tensor_occurrence (n : ℕ) : MatrixTensorOccurrenceStatement n := by
  intro U W T _ _ _ _ _ _ _ _ _ ρ σ τ μ ν hμ hν hρ hτ hρweight hτweight w hw
  letI : LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) U := LieRingModule.compLieHom U ρ
  letI : LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) U := LieModule.compLieHom U ρ
  letI : LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) W := LieModule.compLieHom W σ
  letI : LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) T := LieRingModule.compLieHom T τ
  letI : LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) T := LieModule.compLieHom T τ
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) U :=
    matrixActionIrreducible_lie ρ hρ
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) T :=
    matrixActionIrreducible_lie τ hτ
  obtain ⟨u, hu, huD, huE⟩ := hρweight
  obtain ⟨v, hv, hvD, hvE⟩ := hτweight
  have huD' (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), u⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (μ i : ℂ)) H • u := by
    have h := huD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have hvD' (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), v⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • v := by
    have h := hvD H.val.diag
    rw [H.property.diagonal_diag] at h
    exact h
  have hσ : toEnd ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) W = σ := by
    ext X x
    rfl
  obtain ⟨t, ht⟩ := exists_matrix_tensor_highest_of_rootconditions μ ν hμ u hu huD' huE w
    (hσ.symm ▸ hw)
  have htD (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), t⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • t :=
    (LieModule.mem_weightSpace _ _).mp ht.2.1 H
  have htE (i j : Fin (n + 1)) (hij : i < j) :
      ⁅Matrix.single i j (1 : ℂ), t⁆ = 0 := by
    apply ht.2.2
    rw [← matrixUpperStrictBasis_single (n + 1) ⟨(j, i), hij⟩]
    exact (matrixUpperStrictBasis (n + 1) ⟨(j, i), hij⟩).property
  obtain ⟨F, hFv, _⟩ := matrix_highest_vector_intertwiner ν hν v hv t ht.1 hvD' hvE htD htE
  let f : MatrixTensorIntertwiner ρ σ τ :=
    { F.toLinearMap with
      intertwines := by
        intro X x
        have h := F.map_lie X x
        change F (τ X x) = matrixTensorLieHom ρ σ X (F x) at h
        rw [matrixTensorLieHom_apply] at h
        exact h }
  refine ⟨f, ?_⟩
  intro hf
  have hzero : F v = 0 := congrArg (fun L : T →ₗ[ℂ] U ⊗[ℂ] W ↦ L v) hf
  exact ht.1 (hFv.symm.trans hzero)

end ClassicalFPP.SectionFour
