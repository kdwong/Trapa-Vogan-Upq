import ClassicalFPP.SectionFourContentLeviEigenCoordinates

noncomputable section
open Matrix LieAlgebra ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ) (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a)

local notation "J" => ContentLeviLevelAxes n c a
local notation "E" => originalContentLeviEigenModule n c ((a : ℂ) * Complex.I)
local notation "F" => originalContentLeviNativeModule n c a
local notation "L" => originalRotationLeviLie n c
local notation "e" => originalContentLeviEigenEquiv n c a ha

def originalContentLeviEigenBasis : Module.Basis J ℂ (E).V :=
  (Pi.basisFun ℂ J).map e

local notation "b" => originalContentLeviEigenBasis n c a ha

private theorem eigen_basis_top (k : J) (i : Fin n) :
    ((b) k).val (.inl i) = if i = k.val then 1 else 0 := by
  change (e ((Pi.basisFun ℂ J) k)).val (.inl i) = _
  rw [originalContentLeviEigenEquiv_top]
  by_cases hi : |c i| = a
  · by_cases hik : i = k.val
    · subst i
      simp [k.property]
    · have hsub : (⟨i, hi⟩ : J) ≠ k := fun h ↦ hik (congrArg Subtype.val h)
      simp [hi, hik, hsub]
  · have hik : i ≠ k.val := fun h ↦ hi (h ▸ k.property)
    simp [hi, hik]

theorem originalContentLeviEigenBasis_vector (k : J) :
    (((b) k).val : Fin n ⊕ Fin n → ℂ) =
      Pi.single (.inl k.val) 1 +
        Pi.single (.inr k.val) (-(Complex.I * ((c k.val / a : ℝ) : ℂ))) := by
  change (fun z : Fin n ⊕ Fin n ↦ ((b) k).val z) =
    (fun z : Fin n ⊕ Fin n ↦
      Pi.single (.inl k.val) (1 : ℂ) z +
        Pi.single (.inr k.val) (-(Complex.I * ((c k.val / a : ℝ) : ℂ))) z)
  funext z
  rcases z with i | i
  · rw [eigen_basis_top]
    simp [Pi.single_apply, eq_comm]
  · change (e ((Pi.basisFun ℂ J) k)).val (.inr i) = _
    rw [originalContentLeviEigenEquiv_lower]
    change -(Complex.I * ((c i / a : ℝ) : ℂ)) * ((b) k).val (.inl i) = _
    rw [eigen_basis_top]
    by_cases hik : i = k.val
    · subst i
      simp
    · simp [Pi.single_apply, hik, Ne.symm hik]

/-- The factor action is calculated from the entries of the original
symplectic matrix, rather than from an independently supplied action. -/
theorem originalContentLeviEigen_action_matrix (Y : L) (i k : J) :
    LinearMap.toMatrix b b ((E).action Y) i k =
      (symplecticComplexification Y.val).val (.inl i.val) (.inl k.val) -
        Complex.I * ((c k.val / a : ℝ) : ℂ) *
          (symplecticComplexification Y.val).val (.inl i.val) (.inr k.val) := by
  rw [LinearMap.toMatrix_apply]
  change ((e).symm ((E).action Y ((b) k))) i = _
  rw [originalContentLeviEigenEquiv_symm]
  change ((symplecticComplexification Y.val).val *ᵥ ((b) k).val) (.inl i.val) = _
  rw [originalContentLeviEigenBasis_vector, Matrix.mulVec_add]
  simp only [Pi.add_apply, Matrix.mulVec_single, op_smul_eq_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_one]
  ring

def originalContentLeviNativeBasis : Module.Basis J ℂ (F).V :=
  (b).dualBasis

private theorem dual_matrix {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (basisV : Module.Basis ι ℂ V) (T : Module.End ℂ V)
    (U : Module.End ℂ (Module.Dual ℂ V)) (h : U = Module.Dual.transpose T) :
    LinearMap.toMatrix basisV.dualBasis basisV.dualBasis U = (LinearMap.toMatrix basisV basisV T).transpose := by
  rw [h,LinearMap.toMatrix_transpose]

private theorem neg_dual_matrix {ι V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (basisV : Module.Basis ι ℂ V) (T : Module.End ℂ V)
    (U : Module.End ℂ (Module.Dual ℂ V)) (h : U = -(Module.Dual.transpose T)) :
    LinearMap.toMatrix basisV.dualBasis basisV.dualBasis U = -(LinearMap.toMatrix basisV basisV T).transpose := by
  rw [h,map_neg,LinearMap.toMatrix_transpose]

/-- The actual native unitary factor action on the full Levi. -/
def originalContentLeviFactorLie : L →ₗ⁅ℂ⁆ Matrix J J ℂ :=
  (LinearMap.toMatrixAlgEquiv (originalContentLeviNativeBasis n c a ha)).toLieEquiv.toLieHom.comp
    (F).action

theorem originalContentLeviFactorLie_matrix (Y : L) :
    originalContentLeviFactorLie n c a ha Y =
      -(LinearMap.toMatrix b b ((E).action Y)).transpose := by
  change LinearMap.toMatrix (b).dualBasis (b).dualBasis ((F).action Y) = _
  have hf : (F).action Y = -(Module.Dual.transpose ((E).action Y)) := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    rfl
  exact neg_dual_matrix (b) ((E).action Y) ((F).action Y) hf

theorem originalContentLeviFactorLie_entry (Y : L) (i k : J) :
    originalContentLeviFactorLie n c a ha Y i k =
      -(symplecticComplexification Y.val).val (.inl k.val) (.inl i.val) +
        Complex.I * ((c i.val / a : ℝ) : ℂ) *
          (symplecticComplexification Y.val).val (.inl k.val) (.inr i.val) := by
  rw [originalContentLeviFactorLie_matrix]
  change -LinearMap.toMatrix b b ((E).action Y) k i = _
  rw [originalContentLeviEigen_action_matrix]
  ring

theorem originalContentLeviDeterminant_factor_trace (Y : L) :
    (originalContentLeviDeterminantCharacter n c a).differential Y =
      ((n + 1 : ℕ) : ℂ) * (originalContentLeviFactorLie n c a ha Y).trace := by
  rw [originalContentLeviDeterminant_differential]
  apply congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z)
  exact LinearMap.trace_eq_matrix_trace ℂ (originalContentLeviNativeBasis n c a ha) ((F).action Y)

local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c

private theorem eigen_point_val (f : B →ₐ[ℂ] ℂ) (v : (E).V) :
    ((atPoint f (E).coaction v).val : Fin n ⊕ Fin n → ℂ) =
      (compactLeviComplexDefiningMatrix n c).map f *ᵥ v.val := by
  let S := originalContentLeviEigenspace n c ((a : ℂ) * Complex.I)
  have hn := atPoint_natural f S.inclusion S.inclusion_intertwines.2.symm v
  have hco : (originalContentLeviDefiningModule n c).coaction =
      (originalCompactLeviDefiningGKModule n c).coaction := originalContentLeviDefining_coaction n c
  rw [hco] at hn
  change atPoint f (originalCompactLeviDefiningGKModule n c).coaction v.val =
    (atPoint f (E).coaction v).val at hn
  have hm := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
    Matrix.toLinAlgEquiv' M) (originalCompactLeviDefiningGKModule_compact n c f)
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv'] at hm
  exact hn.symm.trans (LinearMap.congr_fun hm v.val)

theorem originalContentLeviEigen_compact_matrix (f : B →ₐ[ℂ] ℂ) (i k : J) :
    LinearMap.toMatrix b b (atPoint f (E).coaction) i k =
      ((compactLeviComplexDefiningMatrix n c).map f) (.inl i.val) (.inl k.val) -
        Complex.I * ((c k.val / a : ℝ) : ℂ) *
          ((compactLeviComplexDefiningMatrix n c).map f) (.inl i.val) (.inr k.val) := by
  rw [LinearMap.toMatrix_apply]
  change ((e).symm (atPoint f (E).coaction ((b) k))) i = _
  rw [originalContentLeviEigenEquiv_symm]
  rw [eigen_point_val n c a f]
  rw [originalContentLeviEigenBasis_vector, Matrix.mulVec_add]
  simp only [Pi.add_apply, Matrix.mulVec_single, op_smul_eq_smul,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_one]
  ring

def originalContentLeviFactorCompact (k : WithConv (B →ₐ[ℂ] ℂ)) : Matrix J J ℂ :=
  LinearMap.toMatrix (originalContentLeviNativeBasis n c a ha)
    (originalContentLeviNativeBasis n c a ha) (atPoint k.ofConv (F).coaction)

theorem originalContentLeviFactorCompact_matrix (k : WithConv (B →ₐ[ℂ] ℂ)) :
    originalContentLeviFactorCompact n c a ha k =
      (LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv (E).coaction)).transpose := by
  have hf : atPoint k.ofConv (F).coaction =
      Module.Dual.transpose (atPoint (k⁻¹).ofConv (E).coaction) := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    exact Representations.finiteDualModule_atPoint (compactLeviComplexAlgebraicPointsSeparate n c)
      E k f v
  change LinearMap.toMatrix (b).dualBasis (b).dualBasis (atPoint k.ofConv (F).coaction) = _
  exact dual_matrix (b) (atPoint (k⁻¹).ofConv (E).coaction) (atPoint k.ofConv (F).coaction) hf

/-- The determinant power has its full compact character on the actual
native factor, with no additional choice of an inducing character. -/
theorem originalContentLeviDeterminant_factor_point (k : WithConv (B →ₐ[ℂ] ℂ)) :
    k.ofConv ((originalContentLeviDeterminantCharacter n c a).value : B) =
      (originalContentLeviFactorCompact n c a ha k).det ^ (n + 1) := by
  have hc : k.ofConv (pairDeterminantCoefficient F) = (atPoint k.ofConv (F).coaction).det := by
    letI := (F).coaction
    exact (det_atPoint k.ofConv (F).coaction).symm
  change k.ofConv (pairDeterminantCoefficient F ^ (n + 1)) = _
  rw [map_pow, hc, ← LinearMap.det_toMatrix (originalContentLeviNativeBasis n c a ha)]
  rfl

end ClassicalFPP.SectionFour
