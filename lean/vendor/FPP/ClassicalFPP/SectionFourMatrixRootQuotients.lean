import ClassicalFPP.SectionFourMatrixHighestModule
import ClassicalFPP.SectionFivePowerRelations
import ClassicalFPP.SectionFiveDualIrreducible

noncomputable section
open Matrix LieAlgebra LieModule
open TauCeti.UniversalEnvelopingAlgebra
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def matrixRootOpposite (n : ℕ) :
    matrixLowerStrictLie n ≃ₗ⁅ℂ⁆ matrixUpperStrictLie n where
  toFun X := ⟨matrixNegativeTranspose n X.val, by
    change matrixNegativeTranspose n (matrixNegativeTranspose n X.val) ∈ matrixLowerStrictLie n
    have he : matrixNegativeTranspose n (matrixNegativeTranspose n X.val) = X.val := by
      change -(-X.val.transpose).transpose = X.val
      simp
    rw [he]
    exact X.property⟩
  invFun X := ⟨matrixNegativeTranspose n X.val, X.property⟩
  left_inv X := by
    apply Subtype.ext
    change -(-X.val.transpose).transpose = X.val
    simp
  right_inv X := by
    apply Subtype.ext
    change -(-X.val.transpose).transpose = X.val
    simp
  map_add' X Y := Subtype.ext ((matrixNegativeTranspose n).map_add X.val Y.val)
  map_smul' c X := Subtype.ext ((matrixNegativeTranspose n).map_smul c X.val)
  map_lie' := by
    intro X Y
    apply Subtype.ext
    exact (matrixNegativeTranspose n).map_lie X.val Y.val

theorem matrixRootOpposite_simple {n : ℕ} (i : Fin n) :
    matrixRootOpposite (n + 1) (matrixNegativeSimple n i) =
      (-1 : ℂ) • matrixPositiveSimple n i := by
  apply Subtype.ext
  change matrixNegativeTranspose (n + 1) (Matrix.single i.succ i.castSucc (1 : ℂ)) =
    (-1 : ℂ) • Matrix.single i.castSucc i.succ 1
  rw [matrixNegativeTranspose_single, neg_one_smul]

/-- The two quotients by opposite simple-root powers have the same
dimension; negative transpose induces an explicit linear equivalence. -/
theorem matrix_opposite_power_quotient_equiv {n : ℕ} (m : Fin n → ℕ) :
    let J := matrixLowerPowerIdeal n m
    let K := matrixUpperPowerIdeal n m
    ∃ q : (UniversalEnvelopingAlgebra ℂ (matrixLowerStrictLie (n + 1)) ⧸ J) ≃ₗ[ℂ]
        (UniversalEnvelopingAlgebra ℂ (matrixUpperStrictLie (n + 1)) ⧸ K),
      q (J.mkQ 1) = K.mkQ 1 := by
  intro J K
  let f := mapEquiv ℂ (matrixRootOpposite (n + 1))
  have hr (i : Fin n) : f ((UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n i)) ^ (m i + 1)) =
      (-1 : ℂ) ^ (m i + 1) •
        (UniversalEnvelopingAlgebra.ι ℂ (matrixPositiveSimple n i)) ^ (m i + 1) := by
    rw [map_pow]
    have hi : f (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n i)) =
        UniversalEnvelopingAlgebra.ι ℂ (matrixRootOpposite (n + 1) (matrixNegativeSimple n i)) :=
      mapEquiv_ι ℂ (matrixRootOpposite (n + 1)) (matrixNegativeSimple n i)
    rw [hi, matrixRootOpposite_simple, map_smul, smul_pow]
  obtain ⟨q, hq, _⟩ := ClassicalFPP.SectionFive.exists_scaled_relation_quotient_equiv f
    (fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n i)) ^ (m i + 1))
    (fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (matrixPositiveSimple n i)) ^ (m i + 1))
    (fun i ↦ (-1 : ℂ) ^ (m i + 1)) (fun i ↦ pow_ne_zero _ (by norm_num)) hr
  refine ⟨q, ?_⟩
  have he : q (J.mkQ 1) = K.mkQ (f 1) := hq 1
  exact he.trans (congrArg K.mkQ (map_one f))

/-- Augmentation descends through the simple lowering powers and
annihilates every negative-root action. -/
theorem matrix_lower_power_augmentation {n : ℕ} (m : Fin n → ℕ) :
    let p := matrixLowerStrictLie (n + 1)
    let J := matrixLowerPowerIdeal n m
    ∃ l : (UniversalEnvelopingAlgebra ℂ p ⧸ J) →ₗ[ℂ] ℂ,
      l (J.mkQ 1) = 1 ∧ ∀ (X : p) x, l (UniversalEnvelopingAlgebra.ι ℂ X • x) = 0 := by
  intro p J
  let ε : UniversalEnvelopingAlgebra ℂ p →ₐ[ℂ] ℂ :=
    UniversalEnvelopingAlgebra.lift ℂ (0 : p →ₗ⁅ℂ⁆ ℂ)
  have hε (X : p) : ε (UniversalEnvelopingAlgebra.ι ℂ X) = 0 := by
    change UniversalEnvelopingAlgebra.lift ℂ (0 : p →ₗ⁅ℂ⁆ ℂ)
      (UniversalEnvelopingAlgebra.ι ℂ X) = 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hJ : J.restrictScalars ℂ ≤ ε.toLinearMap.ker := by
    intro u hu
    change ε u = 0
    change u ∈ Submodule.span (UniversalEnvelopingAlgebra ℂ p)
      (Set.range fun i ↦ (UniversalEnvelopingAlgebra.ι ℂ (matrixNegativeSimple n i)) ^ (m i + 1)) at hu
    refine Submodule.span_induction (p := fun u _ ↦ ε u = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      rw [map_pow, hε, zero_pow (Nat.succ_ne_zero (m i))]
    · exact map_zero ε
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      change ε (a * x) = 0
      rw [map_mul, hx, mul_zero]
  let l : (UniversalEnvelopingAlgebra ℂ p ⧸ J) →ₗ[ℂ] ℂ :=
    (J.restrictScalars ℂ).liftQ ε.toLinearMap hJ
  have hl (u : UniversalEnvelopingAlgebra ℂ p) : l (J.mkQ u) = ε u := rfl
  refine ⟨l, (hl 1).trans (map_one ε), ?_⟩
  intro X x
  obtain ⟨u, rfl⟩ := J.mkQ_surjective x
  rw [← J.mkQ.map_smul, hl]
  change ε (UniversalEnvelopingAlgebra.ι ℂ X * u) = 0
  rw [map_mul, hε, zero_mul]

end ClassicalFPP.SectionFour
