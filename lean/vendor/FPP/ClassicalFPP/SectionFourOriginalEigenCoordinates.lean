import ClassicalFPP.SectionFourOriginalRotationModule

noncomputable section
open Matrix ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ) (c : Fin r → ℝ)

theorem mem_originalRotationLeviLie_matrix (Y : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    Y ∈ originalRotationLeviLie r c ↔
      Commute ((weightedRotation c).map (algebraMap ℝ ℂ)) (symplecticComplexification Y).val := by
  let e : Module.End ℂ (originalCompactLeviDefiningGKModule r c).V ≃ₐ[ℂ]
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℂ := LinearMap.toMatrixAlgEquiv'
  have he : e ⁅originalCompactRotation r c, (originalCompactLeviDefiningGKModule r c).action Y⁆ =
      (weightedRotation c).map (algebraMap ℝ ℂ) * (symplecticComplexification Y).val -
        (symplecticComplexification Y).val * (weightedRotation c).map (algebraMap ℝ ℂ) := by
    change e.toLieEquiv ⁅originalCompactRotation r c,
      (originalCompactLeviDefiningGKModule r c).action Y⁆ = _
    rw [LieEquiv.map_lie]
    change e (originalCompactRotation r c) * e ((originalCompactLeviDefiningGKModule r c).action Y) -
      e ((originalCompactLeviDefiningGKModule r c).action Y) * e (originalCompactRotation r c) = _
    rw [show e (originalCompactRotation r c) = (weightedRotation c).map (algebraMap ℝ ℂ) from
      LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _,
      show e ((originalCompactLeviDefiningGKModule r c).action Y) =
        (symplecticComplexification Y).val from originalCompactLeviDefiningGKModule_action r c Y]
  change ⁅originalCompactRotation r c, (originalCompactLeviDefiningGKModule r c).action Y⁆ = 0 ↔ _
  constructor
  · intro h
    exact sub_eq_zero.mp (by rw [← he, h, map_zero])
  · intro h
    apply e.injective
    rw [he, map_zero]
    exact sub_eq_zero.mpr h.eq

theorem originalCompactRotation_inl (v : Fin r ⊕ Fin r → ℂ) (i : Fin r) :
    originalCompactRotation r c v (.inl i) = -(c i : ℂ) * v (.inr i) := by
  change (((weightedRotation c).map (algebraMap ℝ ℂ)) *ᵥ v) (.inl i) = _
  simp [weightedRotation, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec,
    Matrix.mulVec_diagonal, Matrix.neg_mulVec, Function.comp_def]

theorem originalCompactRotation_inr (v : Fin r ⊕ Fin r → ℂ) (i : Fin r) :
    originalCompactRotation r c v (.inr i) = (c i : ℂ) * v (.inl i) := by
  change (((weightedRotation c).map (algebraMap ℝ ℂ)) *ᵥ v) (.inr i) = _
  simp [weightedRotation, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec,
    Matrix.mulVec_diagonal, Function.comp_def]

def signedRotationEigenEmbedding (ε : Fin r → ℝ) :
    (Fin r → ℂ) →ₗ[ℂ] (Fin r ⊕ Fin r → ℂ) where
  toFun v := Sum.elim v (fun i ↦ -(Complex.I * (ε i : ℂ)) * v i)
  map_add' v w := by ext (i | i) <;> simp [mul_add]
  map_smul' z v := by ext (i | i) <;> simp [mul_left_comm]

theorem signedRotationEigenEmbedding_eigen (ε : Fin r → ℝ)
    (hε : ∀ i, ε i * ε i = 1) (a : ℝ) (hc : ∀ i, c i = a * ε i)
    (v : Fin r → ℂ) :
    originalCompactRotation r c (signedRotationEigenEmbedding r ε v) =
      ((a : ℂ) * Complex.I) • signedRotationEigenEmbedding r ε v := by
  change (originalCompactRotation r c (signedRotationEigenEmbedding r ε v) : Fin r ⊕ Fin r → ℂ) =
    fun k ↦ ((a : ℂ) * Complex.I) * signedRotationEigenEmbedding r ε v k
  funext k
  rcases k with i | i
  · rw [originalCompactRotation_inl]
    change -(c i : ℂ) * (-(Complex.I * (ε i : ℂ)) * v i) =
      ((a : ℂ) * Complex.I) * v i
    have he : (ε i : ℂ) * (ε i : ℂ) = 1 := by exact_mod_cast hε i
    rw [hc, Complex.ofReal_mul]
    calc
      _ = (a : ℂ) * Complex.I * v i * ((ε i : ℂ) * (ε i : ℂ)) := by ring
      _ = _ := by rw [he, mul_one]
  · rw [originalCompactRotation_inr]
    change (c i : ℂ) * v i =
      ((a : ℂ) * Complex.I) * (-(Complex.I * (ε i : ℂ)) * v i)
    rw [hc, Complex.ofReal_mul]
    calc
      _ = -((a : ℂ) * ((ε i : ℂ) * v i)) * (Complex.I * Complex.I) := by
        rw [Complex.I_mul_I]; ring
      _ = _ := by ring

theorem originalRotationEigen_lower (ε : Fin r → ℝ) (a : ℝ) (ha : a ≠ 0)
    (hc : ∀ i, c i = a * ε i) (v : Fin r ⊕ Fin r → ℂ)
    (hv : originalCompactRotation r c v = ((a : ℂ) * Complex.I) • v) (i : Fin r) :
    v (.inr i) = -(Complex.I * (ε i : ℂ)) * v (.inl i) := by
  have h := congrFun hv (.inr i)
  rw [originalCompactRotation_inr, hc, Complex.ofReal_mul] at h
  change ((a : ℂ) * (ε i : ℂ)) * v (.inl i) =
    ((a : ℂ) * Complex.I) * v (.inr i) at h
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have he : (ε i : ℂ) * v (.inl i) = Complex.I * v (.inr i) :=
    mul_left_cancel₀ haC (by simpa only [mul_assoc] using h)
  calc
    v (.inr i) = -(Complex.I * (Complex.I * v (.inr i))) := by
      rw [← mul_assoc, Complex.I_mul_I]; ring
    _ = -(Complex.I * ((ε i : ℂ) * v (.inl i))) := by rw [he]
    _ = _ := by ring

variable (hB : ClassicalFPP.RationalComodule.AlgebraicPointsSeparate
    (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra r c))

/-- The explicit original eigenvectors form the full positive eigenspace. -/
def originalSignedEigenEquiv (ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i) :
    (Fin r → ℂ) ≃ₗ[ℂ] (originalRotationEigenspaceModule r c hB ((a : ℂ) * Complex.I)).V where
  toFun v := ⟨signedRotationEigenEmbedding r ε v,
    (mem_originalRotationEigenspace r c hB _ _).mpr
      (signedRotationEigenEmbedding_eigen r c ε hε a hc v)⟩
  invFun v i := v.val (.inl i)
  left_inv v := rfl
  right_inv v := by
    apply Subtype.ext
    funext k
    rcases k with i | i
    · rfl
    · exact (originalRotationEigen_lower r c ε a ha hc v.val
        ((mem_originalRotationEigenspace r c hB _ _).mp v.property) i).symm
  map_add' v w := Subtype.ext ((signedRotationEigenEmbedding r ε).map_add v w)
  map_smul' z v := Subtype.ext ((signedRotationEigenEmbedding r ε).map_smul z v)

def originalSignedEigenBasis (ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i) :=
  (Pi.basisFun ℂ (Fin r)).map (originalSignedEigenEquiv r c hB ε hε a ha hc)

theorem originalSignedEigen_finrank (ε : Fin r → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (a : ℝ) (ha : a ≠ 0) (hc : ∀ i, c i = a * ε i) :
    Module.finrank ℂ (originalRotationEigenspaceModule r c hB ((a : ℂ) * Complex.I)).V = r := by
  calc
    _ = Module.finrank ℂ (Fin r → ℂ) :=
      (originalSignedEigenEquiv r c hB ε hε a ha hc).symm.finrank_eq
    _ = r := by simp

def compactFactorSigns (p q : ℕ) : Fin (p + q) → ℝ := compactFactorSignedLevel p q 1

theorem compactFactorSigns_square (p q : ℕ) (i : Fin (p + q)) :
    compactFactorSigns p q i * compactFactorSigns p q i = 1 := by
  cases h : finSumFinEquiv.symm i <;> simp [compactFactorSigns, compactFactorSignedLevel, h]

theorem compactFactorSignedLevel_eq_mul_sign (p q : ℕ) (a : ℝ) (i : Fin (p + q)) :
    compactFactorSignedLevel p q a i = a * compactFactorSigns p q i := by
  cases h : finSumFinEquiv.symm i <;> simp [compactFactorSigns, compactFactorSignedLevel, h]

def originalPositiveFactorDefiningEquiv (p q : ℕ) (a : ℝ) (ha : 0 < a) :=
  originalSignedEigenEquiv (p + q) (compactFactorSignedLevel p q a)
    (compactFactorAlgebraicPointsSeparate p q a ha) (compactFactorSigns p q)
    (compactFactorSigns_square p q) a (ne_of_gt ha)
    (compactFactorSignedLevel_eq_mul_sign p q a)

instance originalPositiveFactorDefiningModule_finite (p q : ℕ) (a : ℝ) (ha : 0 < a) :
    FiniteDimensional ℂ (originalPositiveFactorDefiningModule p q a ha).V :=
  FiniteDimensional.of_injective
    (originalPositiveFactorDefiningEquiv p q a ha).symm.toLinearMap
    (originalPositiveFactorDefiningEquiv p q a ha).symm.injective

theorem originalPositiveFactorDefining_finrank (p q : ℕ) (a : ℝ) (ha : 0 < a) :
    Module.finrank ℂ (originalPositiveFactorDefiningModule p q a ha).V = p + q :=
  originalSignedEigen_finrank (p + q) (compactFactorSignedLevel p q a)
    (compactFactorAlgebraicPointsSeparate p q a ha) (compactFactorSigns p q)
    (compactFactorSigns_square p q) a (ne_of_gt ha)
    (compactFactorSignedLevel_eq_mul_sign p q a)

end ClassicalFPP.SectionFour
