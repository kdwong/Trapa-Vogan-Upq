import ClassicalFPP.SectionFourOriginalStabilizerCoefficients
import ClassicalFPP.SectionFourOriginalCompactRestriction

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule TauCeti.Comodule
open ClassicalFPP.SectionSix
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem kernel_eq_of_factors {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (r : A →ₐ[ℂ] B) (J : Ideal A)
    (hJ : J ≤ RingHom.ker r.toRingHom)
    (hf : ∀ (S : Type) [CommRing S] [Algebra ℂ S] (p : A →ₐ[ℂ] S),
      J ≤ RingHom.ker p.toRingHom →
      ∃ e : B →ₐ[ℂ] S, e.comp r = p) :
    RingHom.ker r.toRingHom = J := by
  apply le_antisymm
  · let p := Ideal.Quotient.mkₐ ℂ J
    have hp : J ≤ RingHom.ker p.toRingHom := by
      intro a ha
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    obtain ⟨e, he⟩ := hf (A ⧸ J) p hp
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hzero : r a = 0 := ha
    change p a = 0
    exact (AlgHom.congr_fun he a).symm.trans
      (by change e (r a) = 0; rw [hzero, map_zero])
  · exact hJ

variable (n : ℕ)
local notation "K" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin n ⊕ Fin n
local notation "spR" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] spR

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem originalAdjoint_specialize_coefficient (p : A →ₐ[ℂ] S) (X : g) (i j : Idx) :
    originalLeftComponent (originalLieMatrixEntry n i j)
        (TensorProduct.map LinearMap.id p.toLinearMap ((compactOriginalAdjoint n).coact X)) =
      ((compactComplexDefiningMatrix n).map p *
        (symplecticComplexification X).val.map (algebraMap ℂ S) *
          ((compactComplexDefiningMatrix n).map p).transpose) i j := by
  rw [originalLeftComponent_map, compactOriginalAdjoint_coefficient]
  have hm : ((symplecticComplexification X).val.map (algebraMap ℂ A)).map p =
      (symplecticComplexification X).val.map (algebraMap ℂ S) := by
    ext k l
    exact p.commutes _
  change ((compactComplexDefiningMatrix n *
    (symplecticComplexification X).val.map (algebraMap ℂ A) *
      (compactComplexDefiningMatrix n).transpose).map p) i j = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hm]

/-- The original adjoint stabilizer equation, over every complex coefficient algebra. -/
theorem originalAdjoint_specialize_fixed_iff (p : A →ₐ[ℂ] S) (X : g) :
    TensorProduct.map LinearMap.id p.toLinearMap ((compactOriginalAdjoint n).coact X) =
        X ⊗ₜ[ℂ] (1 : S) ↔
      Commute ((compactComplexDefiningMatrix n).map p)
        ((symplecticComplexification X).val.map (algebraMap ℂ S)) := by
  have hO : ((compactComplexDefiningMatrix n).map p).transpose *
      (compactComplexDefiningMatrix n).map p = 1 := by
    have h := congrArg (fun M : Matrix Idx Idx A ↦ M.map p)
      (compactComplexDefiningMatrix_orthogonal n)
    simpa only [Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero p) (map_one p)] using h
  rw [← orthogonal_preserves_form_iff_commute _ _ hO]
  constructor
  · intro h
    ext i j
    have he := congrArg (originalLeftComponent (originalLieMatrixEntry n i j)) h
    rw [originalAdjoint_specialize_coefficient, originalLeftComponent_tmul] at he
    simpa only [originalLieMatrixEntry_apply, Algebra.smul_def, mul_one,
      Matrix.map_apply] using he
  · intro h
    apply originalLieMatrixEntry_tensor_ext n
    intro i j
    rw [originalAdjoint_specialize_coefficient, originalLeftComponent_tmul, h]
    simp only [Matrix.map_apply, originalLieMatrixEntry_apply, Algebra.smul_def, mul_one]

theorem originalNativeParameterElement_scalar_matrix (c : Fin n → ℝ) :
    (symplecticComplexification (originalNativeParameterElement n c)).val.map
        (algebraMap ℂ S) =
      algebraMap ℂ S Complex.I • (weightedRotation c).map (algebraMap ℝ S) := by
  rw [originalNativeParameterElement_matrix]
  ext i j
  change algebraMap ℂ S (Complex.I * algebraMap ℝ ℂ (weightedRotation c i j)) =
    algebraMap ℂ S Complex.I * algebraMap ℝ S (weightedRotation c i j)
  rw [map_mul, ← IsScalarTower.algebraMap_apply ℝ ℂ S]

/-- The ideal expressing that the original adjoint coaction fixes a vector. -/
def originalAdjointStabilizerIdeal (X : g) : Ideal A :=
  Ideal.span (Set.range fun f : Module.Dual ℂ g ↦
    TensorProduct.lid ℂ A
      (f.rTensor A ((compactOriginalAdjoint n).coact X - X ⊗ₜ[ℂ] (1 : A))))

theorem originalAdjointStabilizerIdeal_le_ker_iff (X : g) (p : A →ₐ[ℂ] S) :
    originalAdjointStabilizerIdeal n X ≤ RingHom.ker p.toRingHom ↔
      TensorProduct.map LinearMap.id p.toLinearMap ((compactOriginalAdjoint n).coact X) =
        X ⊗ₜ[ℂ] (1 : S) := by
  let d := (compactOriginalAdjoint n).coact X - X ⊗ₜ[ℂ] (1 : A)
  constructor
  · intro h
    have hz : TensorProduct.map LinearMap.id p.toLinearMap d = 0 := by
      apply originalLieMatrixEntry_tensor_ext n
      intro i j
      rw [originalLeftComponent_map, map_zero]
      have hf : TensorProduct.lid ℂ A ((originalLieMatrixEntry n i j).rTensor A d) ∈
          originalAdjointStabilizerIdeal n X :=
        Ideal.subset_span ⟨originalLieMatrixEntry n i j, rfl⟩
      have hp : p (TensorProduct.lid ℂ A
          ((originalLieMatrixEntry n i j).rTensor A d)) = 0 := h hf
      exact (congrArg p (originalLeftComponent_eq_lid
        (originalLieMatrixEntry n i j) d)).trans hp
    have he : TensorProduct.map LinearMap.id p.toLinearMap
          ((compactOriginalAdjoint n).coact X) -
        X ⊗ₜ[ℂ] (1 : S) = 0 := by
      simpa only [d, map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, map_one] using hz
    exact sub_eq_zero.mp he
  · intro h
    apply Ideal.span_le.mpr
    rintro a ⟨f, rfl⟩
    have hz : TensorProduct.map LinearMap.id p.toLinearMap d = 0 := by
      simpa only [d, map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, map_one] using sub_eq_zero.mpr h
    change p (TensorProduct.lid ℂ A (f.rTensor A d)) = 0
    exact (congrArg p (originalLeftComponent_eq_lid f d)).symm.trans
      ((originalLeftComponent_map f p.toLinearMap d).symm.trans
        ((congrArg (originalLeftComponent f) hz).trans (map_zero _)))

theorem originalAdjoint_specialize_grading_fixed_iff (c : Fin n → ℝ)
    (p : A →ₐ[ℂ] S) :
    TensorProduct.map LinearMap.id p.toLinearMap
        ((compactOriginalAdjoint n).coact (originalNativeParameterElement n c)) =
      originalNativeParameterElement n c ⊗ₜ[ℂ] (1 : S) ↔
      Commute ((compactComplexDefiningMatrix n).map p)
        ((weightedRotation c).map (algebraMap ℝ S)) := by
  rw [originalAdjoint_specialize_fixed_iff,
    originalNativeParameterElement_scalar_matrix]
  constructor
  · intro h
    have he : algebraMap ℂ S Complex.I •
        ((compactComplexDefiningMatrix n).map p *
          (weightedRotation c).map (algebraMap ℝ S)) =
      algebraMap ℂ S Complex.I •
        ((weightedRotation c).map (algebraMap ℝ S) *
          (compactComplexDefiningMatrix n).map p) := by
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using h.eq
    have hi : algebraMap ℂ S (-Complex.I) * algebraMap ℂ S Complex.I = 1 := by
      rw [← map_mul]
      norm_num [Complex.I_sq]
    have hc := congrArg (fun M : Matrix Idx Idx S ↦ algebraMap ℂ S (-Complex.I) • M) he
    apply (commute_iff_eq _ _).mpr
    simpa only [smul_smul, hi, one_smul] using hc
  · intro h
    change (compactComplexDefiningMatrix n).map p *
        (algebraMap ℂ S Complex.I • (weightedRotation c).map (algebraMap ℝ S)) =
      (algebraMap ℂ S Complex.I • (weightedRotation c).map (algebraMap ℝ S)) *
        (compactComplexDefiningMatrix n).map p
    rw [Matrix.mul_smul, Matrix.smul_mul, h.eq]

theorem compactLeviComplexDefiningMatrix_commute_rotation (c : Fin n → ℝ) :
    Commute (compactLeviComplexDefiningMatrix n c)
      ((weightedRotation c).map
        (algebraMap ℝ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))) := by
  let L := compactLeviCoordinateAlgebra n c
  let B := ℂ ⊗[ℝ] L
  let f : L →ₐ[ℝ] B := Algebra.TensorProduct.includeRight
  have hW : ((weightedRotation c).map (algebraMap ℝ L)).map f =
      (weightedRotation c).map (algebraMap ℝ B) := by
    ext i j
    exact f.commutes _
  have he := congrArg (fun M : Matrix Idx Idx L ↦ M.map f)
    (compactLeviGenericMatrix_commute_rotation n c).eq
  rw [Matrix.map_mul, Matrix.map_mul, hW] at he
  exact he

/-- The actual compact Levi fixes the original grading as a rational
coaction identity, without a point-separation hypothesis on its ring. -/
theorem originalCompactLeviAdjoint_fixes_grading (c : Fin n → ℝ) :
    (originalCompactLeviAmbientPair n c).adjoint.coact
        (originalNativeParameterElement n c) =
      originalNativeParameterElement n c ⊗ₜ[ℂ]
        (1 : ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) := by
  apply (originalAdjoint_specialize_grading_fixed_iff n c
    (compactLeviComplexRestriction n c).toAlgHom).mpr
  exact (compactLeviComplexDefiningMatrix_restriction n c) ▸
    compactLeviComplexDefiningMatrix_commute_rotation n c

theorem exists_compactLeviComplex_factor (c : Fin n → ℝ) (p : A →ₐ[ℂ] S)
    (hc : Commute ((compactComplexDefiningMatrix n).map p)
      ((weightedRotation c).map (algebraMap ℝ S))) :
    ∃ e : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) →ₐ[ℂ] S,
      e.comp (compactLeviComplexRestriction n c).toAlgHom = p := by
    let U := (compactComplexDefiningMatrix n).map p
    have hX : U ∈ Matrix.symplecticGroup (Fin n) S :=
      SymplecticGroup.map_mem
        (SymplecticGroup.mem_iff'.mpr (compactComplexDefiningMatrix_symplectic n)) p
    have hO : U.transpose * U = 1 := by
      have h := congrArg (fun M : Matrix Idx Idx A ↦ M.map p)
        (compactComplexDefiningMatrix_orthogonal n)
      simpa only [Matrix.map_mul, Matrix.transpose_map,
        Matrix.map_one _ (map_zero p) (map_one p)] using h
    let e : (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c) →ₐ[ℂ] S :=
      AlgHom.liftEquiv ℝ ℂ (compactLeviCoordinateAlgebra n c) S
        (compactLeviCoordinateEval n c U hX hO hc)
    have heMatrix : (compactLeviComplexDefiningMatrix n c).map e = U := by
      ext i j
      change e ((1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix n c i j) = U i j
      dsimp only [e]
      rw [AlgHom.liftEquiv_tmul, one_smul]
      exact congrArg (fun M : Matrix Idx Idx S ↦ M i j)
        (compactLeviCoordinateEval_matrix n c U hX hO hc)
    have he : e.comp (compactLeviComplexRestriction n c).toAlgHom = p := by
      apply compactComplexCoordinate_ext n
      have hm := heMatrix
      rw [compactLeviComplexDefiningMatrix_restriction, Matrix.map_map] at hm
      exact hm
    exact ⟨e, he⟩

/-- The original three-form compact Levi quotient is exactly the
algebraic adjoint stabilizer of the original grading element. -/
theorem compactLeviComplexRestriction_kernel (c : Fin n → ℝ) :
    RingHom.ker (compactLeviComplexRestriction n c).toAlgHom.toRingHom =
      originalAdjointStabilizerIdeal n (originalNativeParameterElement n c) := by
  apply kernel_eq_of_factors
  · apply (originalAdjointStabilizerIdeal_le_ker_iff n _
      (compactLeviComplexRestriction n c).toAlgHom).mpr
    exact originalCompactLeviAdjoint_fixes_grading n c
  · intro S _ _ p hp
    exact exists_compactLeviComplex_factor n (S := S) c p
      ((originalAdjoint_specialize_grading_fixed_iff n (S := S) c p).mp
        ((originalAdjointStabilizerIdeal_le_ker_iff n (S := S)
          (originalNativeParameterElement n c) p).mp hp))

end ClassicalFPP.SectionFour
