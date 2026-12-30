import ClassicalFPP.SectionFourCompactLeviPoints
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import TauCeti.Algebra.Bialgebra.TensorProduct

noncomputable section

open Matrix ClassicalFPP.SectionSix TauCeti.GeneralLinear Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)

private abbrev leftContents := c ∘ e.symm ∘ Sum.inl
private abbrev rightContents := c ∘ e.symm ∘ Sum.inr

private def splitAxes : (Fin n ⊕ Fin n) ≃ ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q)) :=
  (Equiv.sumCongr e e).trans (Equiv.sumSumSumComm (Fin p) (Fin q) (Fin p) (Fin q))

/-- Reindex the original symplectic axes by the two sets in the partition. -/
abbrev compactLeviProductMatrixReindex (R : Type) [CommRing R] :=
  Matrix.reindexAlgEquiv R R (splitAxes e)

private abbrev reindexBlocks (R : Type) [CommRing R] := compactLeviProductMatrixReindex e R

theorem compactLeviProductMatrixReindex_J (R : Type) [CommRing R] :
    reindexBlocks e R (Matrix.J (Fin n) R) =
      Matrix.fromBlocks (Matrix.J (Fin p) R) 0 0 (Matrix.J (Fin q) R) := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [reindexBlocks, compactLeviProductMatrixReindex, splitAxes, Matrix.reindex,
      Matrix.J, Matrix.fromBlocks, Matrix.one_apply, e.symm.injective.eq_iff]

theorem compactLeviProductMatrixReindex_rotation (R : Type) [CommRing R] [Algebra ℝ R] :
    reindexBlocks e R ((weightedRotation c).map (algebraMap ℝ R)) =
      Matrix.fromBlocks ((weightedRotation (leftContents c e)).map (algebraMap ℝ R)) 0 0
        ((weightedRotation (rightContents c e)).map (algebraMap ℝ R)) := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l)) <;>
    simp [reindexBlocks, compactLeviProductMatrixReindex, splitAxes, Matrix.reindex,
      weightedRotation, Matrix.fromBlocks, Matrix.diagonal_apply, e.symm.injective.eq_iff]

local notation "L" => compactLeviCoordinateAlgebra n c
local notation "A" => compactLeviCoordinateAlgebra p (leftContents c e)
local notation "B" => compactLeviCoordinateAlgebra q (rightContents c e)

private def originalBlocks := reindexBlocks e L (compactLeviGenericMatrix n c)

private theorem originalBlocks_eq
    (hsep : ∀ i j, leftContents c e i ≠ rightContents c e j) :
    originalBlocks c e = Matrix.fromBlocks (originalBlocks c e).toBlocks₁₁ 0 0
      (originalBlocks c e).toBlocks₂₂ := by
  ext ((i | i) | (j | j)) ((k | k) | (l | l))
  all_goals
    first
    | rfl
    | exact compactLeviGenericMatrix_entry_eq_zero n c _ _ (hsep _ _)
    | exact compactLeviGenericMatrix_entry_eq_zero n c _ _ (hsep _ _).symm

private theorem originalBlocks_orthogonal :
    (originalBlocks c e).transpose * originalBlocks c e = 1 := by
  change reindexBlocks e L (compactLeviGenericMatrix n c).transpose *
    reindexBlocks e L (compactLeviGenericMatrix n c) = 1
  rw [← map_mul, compactLeviGenericMatrix_orthogonal, map_one]

private theorem originalBlocks_symplectic :
    (originalBlocks c e).transpose *
        Matrix.fromBlocks (Matrix.J (Fin p) L) 0 0 (Matrix.J (Fin q) L) *
      originalBlocks c e = Matrix.fromBlocks (Matrix.J (Fin p) L) 0 0 (Matrix.J (Fin q) L) := by
  rw [← compactLeviProductMatrixReindex_J e L]
  change reindexBlocks e L (compactLeviGenericMatrix n c).transpose *
    reindexBlocks e L (Matrix.J (Fin n) L) *
    reindexBlocks e L (compactLeviGenericMatrix n c) = _
  rw [← map_mul, ← map_mul, compactLeviGenericMatrix_symplectic]

private theorem originalBlocks_commute_rotation :
    Commute (originalBlocks c e)
      (Matrix.fromBlocks ((weightedRotation (leftContents c e)).map (algebraMap ℝ L)) 0 0
        ((weightedRotation (rightContents c e)).map (algebraMap ℝ L))) := by
  rw [← compactLeviProductMatrixReindex_rotation c e L]
  exact (compactLeviGenericMatrix_commute_rotation n c).map (reindexBlocks e L)

variable (hsep : ∀ i j, leftContents c e i ≠ rightContents c e j)

include hsep

private theorem originalBlocks_left_forms :
    let X := (originalBlocks c e).toBlocks₁₁
    X ∈ Matrix.symplecticGroup (Fin p) L ∧ X.transpose * X = 1 ∧
      Commute X ((weightedRotation (leftContents c e)).map (algebraMap ℝ L)) := by
  let X := (originalBlocks c e).toBlocks₁₁
  have hO := originalBlocks_orthogonal c e
  have hJ := originalBlocks_symplectic c e
  have hH := (originalBlocks_commute_rotation c e).eq
  rw [originalBlocks_eq c e hsep] at hO hJ hH
  refine ⟨SymplecticGroup.mem_iff'.mpr ?_, ?_, ?_⟩
  · have h := congrArg Matrix.toBlocks₁₁ hJ
    simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₁] using h
  · have h := congrArg Matrix.toBlocks₁₁ hO
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁] at h
    simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₁] using h
  · have h := congrArg Matrix.toBlocks₁₁ hH
    change X * _ = _ * X
    simpa only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, Matrix.toBlocks_fromBlocks₁₁] using h

private theorem originalBlocks_right_forms :
    let Y := (originalBlocks c e).toBlocks₂₂
    Y ∈ Matrix.symplecticGroup (Fin q) L ∧ Y.transpose * Y = 1 ∧
      Commute Y ((weightedRotation (rightContents c e)).map (algebraMap ℝ L)) := by
  let Y := (originalBlocks c e).toBlocks₂₂
  have hO := originalBlocks_orthogonal c e
  have hJ := originalBlocks_symplectic c e
  have hH := (originalBlocks_commute_rotation c e).eq
  rw [originalBlocks_eq c e hsep] at hO hJ hH
  refine ⟨SymplecticGroup.mem_iff'.mpr ?_, ?_, ?_⟩
  · have h := congrArg Matrix.toBlocks₂₂ hJ
    simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.toBlocks_fromBlocks₂₂] using h
  · have h := congrArg Matrix.toBlocks₂₂ hO
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂] at h
    simpa only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.toBlocks_fromBlocks₂₂] using h
  · have h := congrArg Matrix.toBlocks₂₂ hH
    change Y * _ = _ * Y
    simpa only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, Matrix.toBlocks_fromBlocks₂₂] using h

/-- The coordinate morphism obtained by taking the defining matrix on
the first union of signed levels. -/
def compactLeviProductLeft : A →ₐ[ℝ] L :=
  let h := originalBlocks_left_forms c e hsep
  compactLeviCoordinateEval p (leftContents c e) (originalBlocks c e).toBlocks₁₁ h.1 h.2.1 h.2.2

/-- The coordinate morphism for the complementary union of signed levels. -/
def compactLeviProductRight : B →ₐ[ℝ] L :=
  let h := originalBlocks_right_forms c e hsep
  compactLeviCoordinateEval q (rightContents c e) (originalBlocks c e).toBlocks₂₂ h.1 h.2.1 h.2.2

theorem compactLeviProductLeft_matrix :
    (compactLeviGenericMatrix p (leftContents c e)).map (compactLeviProductLeft c e hsep) =
      (originalBlocks c e).toBlocks₁₁ := by
  let h := originalBlocks_left_forms c e hsep
  exact compactLeviCoordinateEval_matrix p (leftContents c e) _ h.1 h.2.1 h.2.2

theorem compactLeviProductRight_matrix :
    (compactLeviGenericMatrix q (rightContents c e)).map (compactLeviProductRight c e hsep) =
      (originalBlocks c e).toBlocks₂₂ := by
  let h := originalBlocks_right_forms c e hsep
  exact compactLeviCoordinateEval_matrix q (rightContents c e) _ h.1 h.2.1 h.2.2

omit hsep

local notation "T" => A ⊗[ℝ] B
local notation "ι₁" => (Algebra.TensorProduct.includeLeft : A →ₐ[ℝ] T)
local notation "ι₂" => (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] T)

private def productLeftMatrix :=
  (compactLeviGenericMatrix p (leftContents c e)).map ι₁

private def productRightMatrix :=
  (compactLeviGenericMatrix q (rightContents c e)).map ι₂

private def productMatrix :=
  (reindexBlocks e T).symm (Matrix.fromBlocks (productLeftMatrix c e) 0 0 (productRightMatrix c e))

private theorem productMatrix_symplectic :
    productMatrix c e ∈ Matrix.symplecticGroup (Fin n) T := by
  have h₁ := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem
    (SymplecticGroup.mem_iff'.mpr (compactLeviGenericMatrix_symplectic p (leftContents c e))) ι₁)
  have h₂ := SymplecticGroup.mem_iff'.mp (SymplecticGroup.map_mem
    (SymplecticGroup.mem_iff'.mpr (compactLeviGenericMatrix_symplectic q (rightContents c e))) ι₂)
  apply SymplecticGroup.mem_iff'.mpr
  apply (reindexBlocks e T).injective
  simp only [map_mul, show ∀ M, reindexBlocks e T (M.transpose) = (reindexBlocks e T M).transpose
      from fun _ ↦ rfl, compactLeviProductMatrixReindex_J, productMatrix, AlgEquiv.apply_symm_apply,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, productLeftMatrix, productRightMatrix, h₁, h₂]

private theorem mapped_orthogonal {r : ℕ} (s : Fin r → ℝ)
    {R : Type} [CommRing R] [Algebra ℝ R] (f : compactLeviCoordinateAlgebra r s →ₐ[ℝ] R) :
    ((compactLeviGenericMatrix r s).map f).transpose * (compactLeviGenericMatrix r s).map f = 1 := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, compactLeviGenericMatrix_orthogonal,
    Matrix.map_one _ (map_zero f) (map_one f)]

private theorem productMatrix_orthogonal :
    (productMatrix c e).transpose * productMatrix c e = 1 := by
  apply (reindexBlocks e T).injective
  simp only [map_mul, show ∀ M, reindexBlocks e T M.transpose = (reindexBlocks e T M).transpose
      from fun _ ↦ rfl, map_one, productMatrix, AlgEquiv.apply_symm_apply, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, productLeftMatrix, productRightMatrix]
  rw [mapped_orthogonal (leftContents c e) ι₁, mapped_orthogonal (rightContents c e) ι₂,
    Matrix.fromBlocks_one]

private theorem mapped_commute_rotation {r : ℕ} (s : Fin r → ℝ)
    {R : Type} [CommRing R] [Algebra ℝ R] (f : compactLeviCoordinateAlgebra r s →ₐ[ℝ] R) :
    Commute ((compactLeviGenericMatrix r s).map f) ((weightedRotation s).map (algebraMap ℝ R)) := by
  have h := congrArg (fun M ↦ Matrix.map M f) (compactLeviGenericMatrix_commute_rotation r s).eq
  rw [Matrix.map_mul, Matrix.map_mul] at h
  have hm : ((weightedRotation s).map (algebraMap ℝ (compactLeviCoordinateAlgebra r s))).map f =
      (weightedRotation s).map (algebraMap ℝ R) := by
    ext i j
    exact f.commutes (weightedRotation s i j)
  rw [hm] at h
  exact h

private theorem productMatrix_commute_rotation :
    Commute (productMatrix c e) ((weightedRotation c).map (algebraMap ℝ T)) := by
  apply (reindexBlocks e T).injective
  simp only [map_mul, compactLeviProductMatrixReindex_rotation, productMatrix, AlgEquiv.apply_symm_apply,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    productLeftMatrix, productRightMatrix, (mapped_commute_rotation (leftContents c e) ι₁).eq,
    (mapped_commute_rotation (rightContents c e) ι₂).eq]

/-- The coordinate morphism given by adjoining the two defining matrices
on the original axes. -/
def compactLeviProductJoin : L →ₐ[ℝ] T :=
  compactLeviCoordinateEval n c (productMatrix c e) (productMatrix_symplectic c e)
    (productMatrix_orthogonal c e) (productMatrix_commute_rotation c e)

theorem compactLeviProductJoin_matrix :
    (compactLeviGenericMatrix n c).map (compactLeviProductJoin c e) = productMatrix c e := by
  apply compactLeviCoordinateEval_matrix

private def compactLeviProductSplit : T →ₐ[ℝ] L :=
  Algebra.TensorProduct.lift (compactLeviProductLeft c e hsep)
    (compactLeviProductRight c e hsep) (fun _ _ ↦ Commute.all _ _)

include hsep in
private theorem compactLeviProductSplit_join :
    (compactLeviProductSplit c e hsep).comp (compactLeviProductJoin c e) = AlgHom.id ℝ L := by
  apply compactLeviCoordinate_ext n c
  change ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e)).map
    (compactLeviProductSplit c e hsep) = _
  rw [compactLeviProductJoin_matrix]
  apply (reindexBlocks e L).injective
  change Matrix.map (reindexBlocks e T (productMatrix c e)) (compactLeviProductSplit c e hsep) =
    originalBlocks c e
  rw [productMatrix, AlgEquiv.apply_symm_apply]
  simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  have h₁ : (productLeftMatrix c e).map (compactLeviProductSplit c e hsep) =
      (compactLeviGenericMatrix p (leftContents c e)).map (compactLeviProductLeft c e hsep) := by
    ext i j
    change (compactLeviProductSplit c e hsep) (ι₁ _) = _
    simp [compactLeviProductSplit]
  have h₂ : (productRightMatrix c e).map (compactLeviProductSplit c e hsep) =
      (compactLeviGenericMatrix q (rightContents c e)).map (compactLeviProductRight c e hsep) := by
    ext i j
    change (compactLeviProductSplit c e hsep) (ι₂ _) = _
    simp [compactLeviProductSplit]
  rw [h₁, h₂, compactLeviProductLeft_matrix, compactLeviProductRight_matrix]
  exact (originalBlocks_eq c e hsep).symm

include hsep in
private theorem compactLeviProductJoin_split :
    (compactLeviProductJoin c e).comp (compactLeviProductSplit c e hsep) = AlgHom.id ℝ T := by
  have hL : (compactLeviProductJoin c e).comp (compactLeviProductLeft c e hsep) = ι₁ := by
    apply compactLeviCoordinate_ext p (leftContents c e)
    change ((compactLeviGenericMatrix p (leftContents c e)).map (compactLeviProductLeft c e hsep)).map
      (compactLeviProductJoin c e) = productLeftMatrix c e
    rw [compactLeviProductLeft_matrix]
    change (reindexBlocks e T ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e))).toBlocks₁₁ = _
    rw [compactLeviProductJoin_matrix, productMatrix, AlgEquiv.apply_symm_apply, Matrix.toBlocks_fromBlocks₁₁]
  have hR : (compactLeviProductJoin c e).comp (compactLeviProductRight c e hsep) = ι₂ := by
    apply compactLeviCoordinate_ext q (rightContents c e)
    change ((compactLeviGenericMatrix q (rightContents c e)).map (compactLeviProductRight c e hsep)).map
      (compactLeviProductJoin c e) = productRightMatrix c e
    rw [compactLeviProductRight_matrix]
    change (reindexBlocks e T ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e))).toBlocks₂₂ = _
    rw [compactLeviProductJoin_matrix, productMatrix, AlgEquiv.apply_symm_apply, Matrix.toBlocks_fromBlocks₂₂]
  apply Algebra.TensorProduct.ext'
  intro x y
  simp only [AlgHom.comp_apply, AlgHom.id_apply, compactLeviProductSplit, Algebra.TensorProduct.lift_tmul, map_mul]
  change ((compactLeviProductJoin c e).comp (compactLeviProductLeft c e hsep)) x *
    ((compactLeviProductJoin c e).comp (compactLeviProductRight c e hsep)) y = x ⊗ₜ[ℝ] y
  rw [hL, hR, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The coordinate algebra of the original compact Levi splits on any
partition with disjoint signed contents. -/
def compactLeviProductCoordinateEquiv : L ≃ₐ[ℝ] T :=
  AlgEquiv.ofAlgHom (compactLeviProductJoin c e) (compactLeviProductSplit c e hsep)
    (compactLeviProductJoin_split c e hsep) (compactLeviProductSplit_join c e hsep)

private theorem definingMatrix_image_counit {r : ℕ} (s : Fin r → ℝ)
    {R : Type} [CommRing R] [Bialgebra ℝ R] (f : compactLeviCoordinateAlgebra r s →ₐc[ℝ] R) :
    ((compactLeviGenericMatrix r s).map f.toAlgHom).map (Bialgebra.counitAlgHom ℝ R) = 1 := by
  let g := f.comp (compactLeviQuotient r s).hom
  have h : ((genericMatrix ℝ (r + r)).map g.toAlgHom).map (Bialgebra.counitAlgHom ℝ R) = 1 := by
    change (genericMatrix ℝ (r + r)).map ((Bialgebra.counitAlgHom ℝ R).comp g.toAlgHom) = _
    rw [BialgHom.counitAlgHom_comp, map_counit_genericMatrix]
  have he := congrArg (toSymplecticBlocks r ℝ) h
  rw [← toSymplecticBlocks_map, map_one] at he
  exact he

private theorem definingMatrix_image_comul {r : ℕ} (s : Fin r → ℝ)
    {R : Type} [CommRing R] [Bialgebra ℝ R] (f : compactLeviCoordinateAlgebra r s →ₐc[ℝ] R) :
    let M := (compactLeviGenericMatrix r s).map f.toAlgHom
    M.map (Bialgebra.comulAlgHom ℝ R) =
      M.map (Algebra.TensorProduct.includeLeft : R →ₐ[ℝ] R ⊗[ℝ] R) *
      M.map (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] R ⊗[ℝ] R) := by
  let g := f.comp (compactLeviQuotient r s).hom
  let N := (genericMatrix ℝ (r + r)).map g.toAlgHom
  have h : N.map (Bialgebra.comulAlgHom ℝ R) =
      N.map (Algebra.TensorProduct.includeLeft : R →ₐ[ℝ] R ⊗[ℝ] R) *
      N.map (Algebra.TensorProduct.includeRight : R →ₐ[ℝ] R ⊗[ℝ] R) := by
    ext i j
    have hc : Coalgebra.comul (R := ℝ) (g (genericMatrix ℝ (r + r) i j)) =
        ∑ k, g (genericMatrix ℝ (r + r) i k) ⊗ₜ[ℝ] g (genericMatrix ℝ (r + r) k j) := by
      rw [← CoalgHomClass.map_comp_comul_apply g]
      simp only [genericMatrix_apply, coordinateHopfAlgebra_comul_X, map_sum, TensorProduct.map_tmul]
      rfl
    change Coalgebra.comul (R := ℝ) (g (genericMatrix ℝ (r + r) i j)) = _
    rw [hc, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [N, Matrix.map_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
    rfl
  have he := congrArg (toSymplecticBlocks r (R ⊗[ℝ] R)) h
  rw [map_mul, ← toSymplecticBlocks_map, ← toSymplecticBlocks_map, ← toSymplecticBlocks_map] at he
  exact he

private theorem productMatrix_counit : (productMatrix c e).map (Bialgebra.counitAlgHom ℝ T) = 1 := by
  apply (reindexBlocks e ℝ).injective
  change (reindexBlocks e T (productMatrix c e)).map (Bialgebra.counitAlgHom ℝ T) = _
  rw [productMatrix, AlgEquiv.apply_symm_apply, map_one]
  simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
  have h₁ := definingMatrix_image_counit (leftContents c e)
    (TauCeti.Bialgebra.TensorProduct.includeLeft (H₁ := A) (H₂ := B))
  have h₂ := definingMatrix_image_counit (rightContents c e)
    (TauCeti.Bialgebra.TensorProduct.includeRight (H₁ := A) (H₂ := B))
  rw [TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom] at h₁
  rw [TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom] at h₂
  rw [productLeftMatrix, productRightMatrix, h₁, h₂, Matrix.fromBlocks_one]

private theorem productMatrix_comul :
    (productMatrix c e).map (Bialgebra.comulAlgHom ℝ T) =
      (productMatrix c e).map (Algebra.TensorProduct.includeLeft : T →ₐ[ℝ] T ⊗[ℝ] T) *
      (productMatrix c e).map (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] T ⊗[ℝ] T) := by
  apply (reindexBlocks e (T ⊗[ℝ] T)).injective
  rw [map_mul (reindexBlocks e (T ⊗[ℝ] T))]
  change (reindexBlocks e T (productMatrix c e)).map (Bialgebra.comulAlgHom ℝ T) =
    (reindexBlocks e T (productMatrix c e)).map
      (Algebra.TensorProduct.includeLeft : T →ₐ[ℝ] T ⊗[ℝ] T) *
    (reindexBlocks e T (productMatrix c e)).map
      (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] T ⊗[ℝ] T)
  rw [productMatrix, AlgEquiv.apply_symm_apply]
  simp only [Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _), Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h₁ := definingMatrix_image_comul (leftContents c e)
    (TauCeti.Bialgebra.TensorProduct.includeLeft (H₁ := A) (H₂ := B))
  have h₂ := definingMatrix_image_comul (rightContents c e)
    (TauCeti.Bialgebra.TensorProduct.includeRight (H₁ := A) (H₂ := B))
  dsimp only at h₁ h₂
  rw [TauCeti.Bialgebra.TensorProduct.includeLeft_toAlgHom] at h₁
  rw [TauCeti.Bialgebra.TensorProduct.includeRight_toAlgHom] at h₂
  rw [productLeftMatrix, productRightMatrix, h₁, h₂]

private theorem compactLeviProductJoin_counit :
    (Bialgebra.counitAlgHom ℝ T).comp (compactLeviProductJoin c e) =
      Bialgebra.counitAlgHom ℝ L := by
  apply compactLeviCoordinate_ext n c
  change ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e)).map
    (Bialgebra.counitAlgHom ℝ T) = _
  rw [compactLeviProductJoin_matrix, productMatrix_counit]
  exact (definingMatrix_image_counit c (BialgHom.id ℝ L)).symm

private theorem compactLeviProductJoin_comul :
    (Algebra.TensorProduct.map (compactLeviProductJoin c e) (compactLeviProductJoin c e)).comp
      (Bialgebra.comulAlgHom ℝ L) = (Bialgebra.comulAlgHom ℝ T).comp (compactLeviProductJoin c e) := by
  let f := compactLeviProductJoin c e
  let f₂ := Algebra.TensorProduct.map f f
  let M := compactLeviGenericMatrix n c
  have hs := definingMatrix_image_comul c (BialgHom.id ℝ L)
  change M.map (Bialgebra.comulAlgHom ℝ L) =
    M.map (Algebra.TensorProduct.includeLeft : L →ₐ[ℝ] L ⊗[ℝ] L) *
    M.map (Algebra.TensorProduct.includeRight : L →ₐ[ℝ] L ⊗[ℝ] L) at hs
  have hl : (M.map (Algebra.TensorProduct.includeLeft : L →ₐ[ℝ] L ⊗[ℝ] L)).map f₂ =
      (M.map f).map (Algebra.TensorProduct.includeLeft : T →ₐ[ℝ] T ⊗[ℝ] T) := by
    ext i j
    exact (Algebra.TensorProduct.map_tmul f f (M i j) (1 : L)).trans
      (congrArg (fun z : T ↦ f (M i j) ⊗ₜ[ℝ] z) (map_one f))
  have hr : (M.map (Algebra.TensorProduct.includeRight : L →ₐ[ℝ] L ⊗[ℝ] L)).map f₂ =
      (M.map f).map (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] T ⊗[ℝ] T) := by
    ext i j
    exact (Algebra.TensorProduct.map_tmul f f (1 : L) (M i j)).trans
      (congrArg (fun z : T ↦ z ⊗ₜ[ℝ] f (M i j)) (map_one f))
  refine compactLeviCoordinate_ext n c (S := T ⊗[ℝ] T)
    (f := f₂.comp (Bialgebra.comulAlgHom ℝ L))
    (g := (Bialgebra.comulAlgHom ℝ T).comp f) ?_
  change (M.map (Bialgebra.comulAlgHom ℝ L)).map f₂ = (M.map f).map (Bialgebra.comulAlgHom ℝ T)
  rw [hs, Matrix.map_mul, hl, hr]
  change ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e)).map _ *
    ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e)).map _ = _
  rw [compactLeviProductJoin_matrix, productMatrix_comul]

/-- The original compact Levi is the product of the two algebraic
compact groups defined by the two unions of signed-content spaces. -/
def compactLeviProductHopfEquiv : L ≃ₐc[ℝ] T :=
  BialgEquiv.ofAlgEquiv (compactLeviProductCoordinateEquiv c e hsep)
    (compactLeviProductJoin_counit c e) (compactLeviProductJoin_comul c e)

include hsep in
theorem compactLeviProductHopfEquiv_matrix :
    compactLeviProductMatrixReindex e T
      ((compactLeviGenericMatrix n c).map (compactLeviProductHopfEquiv c e hsep)) =
    Matrix.fromBlocks ((compactLeviGenericMatrix p (leftContents c e)).map ι₁) 0 0
      ((compactLeviGenericMatrix q (rightContents c e)).map ι₂) := by
  change reindexBlocks e T ((compactLeviGenericMatrix n c).map (compactLeviProductJoin c e)) = _
  rw [compactLeviProductJoin_matrix, productMatrix, AlgEquiv.apply_symm_apply]
  rfl

end ClassicalFPP.SectionFour
