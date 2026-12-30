import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourMatrixHighestModule

/-! A nonzero highest vector of the prescribed dominant weight gives
a homomorphism from the actual irreducible general linear module. -/

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option maxHeartbeats 900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ M
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem matrixVermaPowerQuotient_map
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule M V] [LieModule ℂ M V] [FiniteDimensional ℂ V]
    [Module U V] [IsScalarTower ℂ U V] [SMulCommClass U ℂ V]
    (hcompat : ∀ (X : M) (w : V), (ι X : U) • w = ⁅X, w⁆)
    (μ : Fin (n + 1) → ℂ) (m : Fin n → ℕ)
    (hm : ∀ i, μ i.castSucc - μ i.succ = (m i : ℂ))
    (v : V) (hv : v ≠ 0)
    (hD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) μ H • v)
    (hE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0) :
    let v₀ := compactLieInducedGenerator (matrixUpperLie (n + 1))
      (matrixUpperScalarAction (n + 1) μ) 1
    let N : Submodule U (matrixVerma (n + 1) μ) :=
      Submodule.span U (Set.range fun i ↦ (ι (matrixNegativeSimple n i : M) : U) ^ (m i + 1) • v₀)
    ∃ F : (matrixVerma (n + 1) μ ⧸ N) →ₗ[U] V, F (N.mkQ v₀) = v := by
  intro v₀ N
  let b := matrixUpperLie (n + 1)
  let d := matrixUpperScalarAction (n + 1) μ
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hb (X : b) : ⁅(X : M), v⁆ = matrixUpperWeight (n + 1) μ X • v :=
    matrix_upper_eigen_of_highest μ v hD (matrix_positive_annihilates_of_units v hE) X
  obtain ⟨F, hF, _⟩ := existsUnique_compactLieInduced_lift b d f (by
    intro X c
    change (matrixUpperWeight (n + 1) μ X * c) • v = (ι (X : M) : U) • (c • v)
    rw [hcompat, lie_smul, hb, smul_smul]
    exact congrArg (fun z : ℂ ↦ z • v) (mul_comm _ _))
  have hFv : F v₀ = v := by
    simpa only [f, LinearMap.toSpanSingleton_apply, one_smul] using hF 1
  have hact (X : M) (k : ℕ) : (ι X : U) ^ k • v = (toEnd ℂ M V X ^ k) v := by
    induction k with
    | zero => simp only [pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      simp only [pow_succ', mul_smul, hcompat, Module.End.mul_apply,
        LieModule.toEnd_apply_apply, ih]
  have hN : N ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change F ((ι (matrixNegativeSimple n i : M) : U) ^ (m i + 1) • v₀) = 0
    rw [F.map_smul, hFv, hact]
    exact matrix_highest_simple_power_zero μ i (m i) (hm i) v hv hD
      (hE _ _ i.castSucc_lt_succ)
  exact ⟨N.liftQ F hN, hFv⟩

/-- A highest vector of the same dominant real weight determines an
injective homomorphism from a finite-dimensional irreducible matrix Lie
module. The simple-root weight differences are explicitly integral. -/
theorem matrix_highest_vector_intertwiner_of_integral_gaps
    {T S : Type*} [AddCommGroup T] [Module ℂ T] [LieRingModule M T] [LieModule ℂ M T]
    [AddCommGroup S] [Module ℂ S] [LieRingModule M S] [LieModule ℂ M S]
    [FiniteDimensional ℂ T] [FiniteDimensional ℂ S] [LieModule.IsIrreducible ℂ M T]
    (a : Fin (n + 1) → ℝ) (ha : Antitone a) (m : Fin n → ℕ)
    (hm : ∀ i, a i.castSucc - a i.succ = (m i : ℝ))
    (v : T) (hv : v ≠ 0) (t : S) (ht : t ≠ 0)
    (hvD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • v)
    (hvE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (htD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), t⁆ = matrixRowWeight (n + 1) (fun i ↦ (a i : ℂ)) H • t)
    (htE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), t⁆ = 0) :
    ∃ F : T →ₗ⁅ℂ,M⁆ S, F v = t ∧ Function.Injective F := by
  let μ : Fin (n + 1) → ℂ := fun i ↦ (a i : ℂ)
  let v₀ := compactLieInducedGenerator (matrixUpperLie (n + 1))
    (matrixUpperScalarAction (n + 1) μ) 1
  let N : Submodule U (matrixVerma (n + 1) μ) :=
    Submodule.span U (Set.range fun i ↦ (ι (matrixNegativeSimple n i : M) : U) ^ (m i + 1) • v₀)
  letI : Module U T := asModule ℂ M T
  letI : IsScalarTower ℂ U T := isScalarTower_asModule ℂ M T
  letI : SMulCommClass U ℂ T := ⟨fun u c x ↦ (representation ℂ M T u).map_smul c x⟩
  letI : Module U S := asModule ℂ M S
  letI : IsScalarTower ℂ U S := isScalarTower_asModule ℂ M S
  letI : SMulCommClass U ℂ S := ⟨fun u c x ↦ (representation ℂ M S u).map_smul c x⟩
  have hmc (i : Fin n) : μ i.castSucc - μ i.succ = (m i : ℂ) := by
    simpa only [μ, Complex.ofReal_sub, Complex.ofReal_natCast] using congrArg Complex.ofReal (hm i)
  obtain ⟨F₁, hF₁⟩ := matrixVermaPowerQuotient_map (asModule_ι_smul ℂ M T) μ m hmc v hv hvD hvE
  obtain ⟨F₂, hF₂⟩ := matrixVermaPowerQuotient_map (asModule_ι_smul ℂ M S) μ m hmc t ht htD htE
  have hv₀ : N.mkQ v₀ ≠ 0 := fun hz ↦ hv (by rw [← hF₁, hz, map_zero])
  letI : FiniteDimensional ℂ (matrixVerma (n + 1) μ ⧸ N) :=
    matrixVerma_quotient_finite μ N (fun i ↦ ⟨m i + 1, Submodule.subset_span ⟨i, rfl⟩⟩)
  letI : IsSimpleModule U (matrixVerma (n + 1) μ ⧸ N) :=
    matrixVerma_quotient_isSimple (n + 1) a ha N hv₀
  letI : IsSimpleModule U T :=
    (isIrreducible_iff_isSimpleModule (fun X x ↦ asModule_ι_smul ℂ M T X x)).mp inferInstance
  have hF₁ne : F₁ ≠ 0 := fun hz ↦ hv (by rw [← hF₁, hz, LinearMap.zero_apply])
  have hF₂ne : F₂ ≠ 0 := fun hz ↦ ht (by rw [← hF₂, hz, LinearMap.zero_apply])
  let e : (matrixVerma (n + 1) μ ⧸ N) ≃ₗ[U] T :=
    LinearEquiv.ofBijective F₁ (LinearMap.bijective_of_ne_zero hF₁ne)
  let f : T →ₗ[U] S := F₂.comp e.symm.toLinearMap
  let F : T →ₗ⁅ℂ,M⁆ S :=
    { toLinearMap := f.restrictScalars ℂ
      map_lie' := by
        intro X y
        change f ⁅X, y⁆ = ⁅X, f y⁆
        rw [← asModule_ι_smul ℂ M T, ← asModule_ι_smul ℂ M S]
        exact f.map_smul _ _ }
  refine ⟨F, ?_, ?_⟩
  · have he : e.symm v = N.mkQ v₀ := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hF₁.symm
    change F₂ (e.symm v) = t
    rw [he]
    exact hF₂
  · exact (LinearMap.injective_of_ne_zero hF₂ne).comp e.symm.injective

/-- In particular, every dominant integral highest row has the stated
target-map property for its actual finite-dimensional irreducible module. -/
theorem matrix_highest_vector_intertwiner
    {T S : Type*} [AddCommGroup T] [Module ℂ T] [LieRingModule M T] [LieModule ℂ M T]
    [AddCommGroup S] [Module ℂ S] [LieRingModule M S] [LieModule ℂ M S]
    [FiniteDimensional ℂ T] [FiniteDimensional ℂ S] [LieModule.IsIrreducible ℂ M T]
    (ν : Fin (n + 1) → ℤ) (hν : Antitone ν)
    (v : T) (hv : v ≠ 0) (t : S) (ht : t ≠ 0)
    (hvD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • v)
    (hvE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (htD : ∀ H : matrixDiagonalLie (n + 1),
      ⁅(H : M), t⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • t)
    (htE : ∀ i j : Fin (n + 1), i < j → ⁅Matrix.single i j (1 : ℂ), t⁆ = 0) :
    ∃ F : T →ₗ⁅ℂ,M⁆ S, F v = t ∧ Function.Injective F := by
  let a : Fin (n + 1) → ℝ := fun i ↦ (ν i : ℝ)
  let m : Fin n → ℕ := fun i ↦ (ν i.castSucc - ν i.succ).toNat
  have ha : Antitone a := fun i j hij ↦ by
    change (ν j : ℝ) ≤ (ν i : ℝ)
    exact_mod_cast hν hij
  have hm (i : Fin n) : a i.castSucc - a i.succ = (m i : ℝ) := by
    have hnonneg : 0 ≤ ν i.castSucc - ν i.succ := sub_nonneg.mpr (hν i.castSucc_le_succ)
    have he : ν i.castSucc - ν i.succ = (m i : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
    change (ν i.castSucc : ℝ) - (ν i.succ : ℝ) = (m i : ℝ)
    exact_mod_cast he
  apply matrix_highest_vector_intertwiner_of_integral_gaps a ha m hm v hv t ht
  · simpa only [a, Complex.ofReal_intCast] using hvD
  · exact hvE
  · simpa only [a, Complex.ofReal_intCast] using htD
  · exact htE

end ClassicalFPP.SectionFour
