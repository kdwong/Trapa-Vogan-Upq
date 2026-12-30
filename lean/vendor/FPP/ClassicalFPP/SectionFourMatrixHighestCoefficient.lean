import ClassicalFPP.SectionFourMatrixRootQuotients

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def matrixLowerLie (r : ℕ) : LieSubalgebra ℂ (Matrix (Fin r) (Fin r) ℂ) :=
  (matrixUpperLie r).comap (matrixNegativeTranspose r).toLieHom

theorem matrixLowerLie_mem_iff (r : ℕ) (X : Matrix (Fin r) (Fin r) ℂ) :
    X ∈ matrixLowerLie r ↔ ∀ i j : Fin r, i < j → X i j = 0 := by
  change (∀ i j : Fin r, j < i → (-X.transpose) i j = 0) ↔ _
  simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_eq_zero]
  exact ⟨fun h i j hij ↦ h j i hij, fun h i j hij ↦ h j i hij⟩

theorem matrix_opposite_triangular_isCompl (r : ℕ) :
    IsCompl (matrixUpperStrictLie r).toSubmodule (matrixLowerLie r).toSubmodule := by
  exact ((Submodule.orderIsoMapComap (matrixNegativeTranspose r).toLinearEquiv).symm.isCompl_iff).mp
    (matrix_triangular_isCompl r)

theorem matrixLower_decompose (r : ℕ) (X : matrixLowerLie r) :
    ∃ D : matrixDiagonalLie r, ∃ F : matrixLowerStrictLie r,
      (X : Matrix (Fin r) (Fin r) ℂ) = (D : Matrix (Fin r) (Fin r) ℂ) + (F : Matrix (Fin r) (Fin r) ℂ) := by
  let D := matrixDiagonalParameter r X.val.diag
  refine ⟨D, ⟨X.val - D.val, ?_⟩, by dsimp only; abel⟩
  intro i j hij
  change X.val i j - (Matrix.diagonal X.val.diag) i j = 0
  rcases hij.eq_or_lt with h | h
  · subst j; simp
  · rw [(matrixLowerLie_mem_iff r X.val).mp X.property i j h,
      Matrix.diagonal_apply_ne X.val.diag h.ne, sub_self]

theorem matrixDiagonal_normalizes_lower (r : ℕ) (H : matrixDiagonalLie r)
    (X : matrixLowerStrictLie r) :
    ⁅(H : Matrix (Fin r) (Fin r) ℂ), (X : Matrix (Fin r) (Fin r) ℂ)⁆ ∈ matrixLowerStrictLie r := by
  intro i j hij
  change (H.val * X.val) i j - (X.val * H.val) i j = 0
  rw [← H.property.diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal, X.property i j hij]
  simp

theorem matrixDiagonal_normalizes_upper (r : ℕ) (H : matrixDiagonalLie r)
    (X : matrixUpperStrictLie r) :
    ⁅(H : Matrix (Fin r) (Fin r) ℂ), (X : Matrix (Fin r) (Fin r) ℂ)⁆ ∈ matrixUpperStrictLie r := by
  apply (matrixUpperStrictLie_mem_iff r _).mpr
  intro i j hij
  change (H.val * X.val) i j - (X.val * H.val) i j = 0
  rw [← H.property.diagonal_diag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    (matrixUpperStrictLie_mem_iff r X.val).mp X.property i j hij]
  simp

/-- The normalized highest coefficient is a cyclic lowest vector of
the contragredient module under the positive triangular algebra. -/
theorem matrix_highest_coefficient {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
    [LieModule ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
    [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) V]
    (a : Fin (n + 1) → ℝ) (ha : Antitone a) (m : Fin n → ℕ)
    (hm : ∀ i, a i.castSucc - a i.succ = (m i : ℝ))
    (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), v⁆ =
        matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) :
    ∃ φ : Module.Dual ℂ V, φ v = 1 ∧
      (∀ (H : matrixDiagonalLie (n + 1)) x,
        φ ⁅(H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), x⁆ =
          matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • φ x) ∧
      (∀ (X : matrixLowerStrictLie (n + 1)) x,
        φ ⁅(X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), x⁆ = 0) ∧
      LieSubmodule.lieSpan ℂ (matrixUpperStrictLie (n + 1)) {φ} = ⊤ := by
  let M := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  let μ : Fin (n + 1) → ℂ := fun i ↦ (a i : ℂ)
  obtain ⟨E, hEv, hEact⟩ := matrix_lower_power_presentation a ha m hm v hv hD hE
  obtain ⟨l, hl, hlact⟩ := matrix_lower_power_augmentation m
  let φ : Module.Dual ℂ V := l.comp E.symm.toLinearMap
  have hφv : φ v = 1 := by
    rw [← hEv]
    change l (E.symm (E ((matrixLowerPowerIdeal n m).mkQ 1))) = 1
    rw [E.symm_apply_apply]
    exact hl
  have hneg (X : matrixLowerStrictLie (n + 1)) (x : V) : φ ⁅(X : M), x⁆ = 0 := by
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [← hEact]
    change l (E.symm (E (UniversalEnvelopingAlgebra.ι ℂ X • y))) = 0
    rw [E.symm_apply_apply]
    exact hlact X y
  have hb (Y : M) (hY : Y ∈ matrixUpperLie (n + 1)) : ∃ c : ℂ, ⁅Y, v⁆ = c • v :=
    ⟨matrixUpperWeight (n + 1) μ ⟨Y, hY⟩,
      matrix_upper_eigen_of_highest μ v hD (matrix_positive_annihilates_of_units v hE) ⟨Y, hY⟩⟩
  have hcartan (H : matrixDiagonalLie (n + 1)) (x : V) :
      φ ⁅(H : M), x⁆ = matrixRowWeight (n + 1) μ H • φ x := by
    let f : V →ₗ[ℂ] ℂ := φ.comp (toEnd ℂ M V (H : M))
    let g : V →ₗ[ℂ] ℂ := matrixRowWeight (n + 1) μ H • φ
    have hf (X : M) (hX : X ∈ matrixLowerStrictLie (n + 1)) (w : V) : f ⁅X, w⁆ = 0 := by
      change φ ⁅(H : M), ⁅X, w⁆⁆ = 0
      rw [leibniz_lie, map_add, hneg ⟨⁅(H : M), X⁆,
        matrixDiagonal_normalizes_lower (n + 1) H ⟨X, hX⟩⟩,
        hneg ⟨X, hX⟩, add_zero]
    have hg (X : M) (hX : X ∈ matrixLowerStrictLie (n + 1)) (w : V) : g ⁅X, w⁆ = 0 := by
      change matrixRowWeight (n + 1) μ H • φ ⁅X, w⁆ = 0
      rw [hneg ⟨X, hX⟩, smul_zero]
    have he : f v = g v := by change φ ⁅(H : M), v⁆ = _; rw [hD, map_smul]; rfl
    exact LinearMap.congr_fun (annihilatingLinearMap_eq_of_complementary_eigenvector
      (matrixLowerStrictLie (n + 1)) (matrixUpperLie (n + 1))
      (matrix_triangular_isCompl (n + 1)).sup_eq_top v hv hb f g hf hg he) x
  haveI : LieModule.IsIrreducible ℂ M (Module.Dual ℂ V) :=
    ClassicalFPP.SectionFive.dual_lie_irreducible
  have hne : φ ≠ 0 := fun hz ↦ zero_ne_one (by simpa only [hz, LinearMap.zero_apply] using hφv)
  have hcyclic : LieSubmodule.lieSpan ℂ (matrixUpperStrictLie (n + 1)) {φ} = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    apply lieSpan_eq_top_of_complementary_eigenvector
      (matrixUpperStrictLie (n + 1)) (matrixLowerLie (n + 1))
      (matrix_opposite_triangular_isCompl (n + 1)).sup_eq_top φ hne
    intro Y hY
    obtain ⟨D, F, he⟩ := matrixLower_decompose (n + 1) ⟨Y, hY⟩
    change Y = (D : M) + (F : M) at he
    refine ⟨-matrixRowWeight (n + 1) μ D, ?_⟩
    ext x
    simp only [Module.Dual.lie_apply, LinearMap.smul_apply]
    rw [he, add_lie, map_add, hcartan, hneg, add_zero, neg_smul]
  exact ⟨φ, hφv, hcartan, hneg, hcyclic⟩

end ClassicalFPP.SectionFour
