import ClassicalFPP.SectionSixUnitaryGroupBlocks
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Matrix

/-! Topological group identifications for the positive unitary centralizer factors. -/

noncomputable section
open Matrix Topology Langlands.RealCoveringGroups
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem matrix_subgroup_val_continuous {R : Type*} [Monoid R] [TopologicalSpace R]
    (H : Subgroup Rˣ) : Continuous (fun x : H ↦ (x.val : R)) :=
  Units.continuous_val.comp continuous_subtype_val

theorem continuous_matrix_subgroup_map {G R : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Monoid R] [TopologicalSpace R] (H : Subgroup Rˣ)
    (f : G → H) (hinv : ∀ x, f x⁻¹ = (f x)⁻¹)
    (hval : Continuous (fun x ↦ ((f x).val : R))) : Continuous f := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  apply Units.continuous_iff.mpr
  refine ⟨hval, ?_⟩
  have h := hval.comp continuous_inv
  simpa only [Function.comp_def, hinv, InvMemClass.coe_inv] using h

variable {I : Type*} [Fintype I] [DecidableEq I]

def complexMatrixOfRealBlocks (M : Matrix (I ⊕ I) (I ⊕ I) ℝ) : Matrix I I ℂ :=
  fun i j ↦ ⟨M (.inl i) (.inl j), M (.inr i) (.inl j)⟩

theorem complexMatrixOfRealBlocks_realification (X : Matrix I I ℂ) :
    complexMatrixOfRealBlocks (complexMatrixRealification X) = X := by
  ext i j
  exact Complex.eta (X i j)

theorem continuous_complexMatrixRealification :
    Continuous (complexMatrixRealification (ι := I)) := by
  apply continuous_pi
  rintro (i | i)
  · apply continuous_pi
    rintro (j | j)
    · change Continuous (fun X : Matrix I I ℂ ↦ (X i j).re)
      fun_prop
    · change Continuous (fun X : Matrix I I ℂ ↦ -(X i j).im)
      fun_prop
  · apply continuous_pi
    rintro (j | j)
    · change Continuous (fun X : Matrix I I ℂ ↦ (X i j).im)
      fun_prop
    · change Continuous (fun X : Matrix I I ℂ ↦ (X i j).re)
      fun_prop

theorem continuous_complexMatrixOfRealBlocks :
    Continuous (complexMatrixOfRealBlocks (I := I)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun M : Matrix (I ⊕ I) (I ⊕ I) ℝ ↦
    (⟨M (.inl i) (.inl j), M (.inr i) (.inl j)⟩ : ℂ))
  have hR : Continuous (fun M : Matrix (I ⊕ I) (I ⊕ I) ℝ ↦ M (.inl i) (.inl j)) := by fun_prop
  have hI : Continuous (fun M : Matrix (I ⊕ I) (I ⊕ I) ℝ ↦ M (.inr i) (.inl j)) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (hR.prodMk hI)

theorem unitaryWeightedGroupEquiv_symm_matrix (D : Matrix I I ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 < c i) (g : orthogonalWeightedGroup D c) :
    ((unitaryWeightedGroupEquiv D c hc).symm g).val.val =
      complexMatrixOfRealBlocks (g.val : Matrix (I ⊕ I) (I ⊕ I) ℝ) := by
  have h := congrArg (fun x : orthogonalWeightedGroup D c ↦
    complexMatrixOfRealBlocks (x.val : Matrix (I ⊕ I) (I ⊕ I) ℝ))
    ((unitaryWeightedGroupEquiv D c hc).apply_symm_apply g)
  change complexMatrixOfRealBlocks (complexMatrixRealification
    (((unitaryWeightedGroupEquiv D c hc).symm g).val : Matrix I I ℂ)) = _ at h
  simpa only [complexMatrixOfRealBlocks_realification] using h

def unitaryWeightedGroupTopologicalEquiv (D : Matrix I I ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 < c i) : unitaryWeightedGroup D c ≃ₜ* orthogonalWeightedGroup D c where
  __ := unitaryWeightedGroupEquiv D c hc
  continuous_toFun := by
    apply continuous_matrix_subgroup_map _ _ (unitaryWeightedGroupEquiv D c hc).map_inv
    exact continuous_complexMatrixRealification.comp (matrix_subgroup_val_continuous _)
  continuous_invFun := by
    apply continuous_matrix_subgroup_map _ _ (unitaryWeightedGroupEquiv D c hc).symm.map_inv
    simp_rw [unitaryWeightedGroupEquiv_symm_matrix]
    exact continuous_complexMatrixOfRealBlocks.comp (matrix_subgroup_val_continuous _)

variable {B : Type*} [Fintype B] [DecidableEq B]
  {J : B → Type*} [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]

theorem continuous_complex_blockDiagonal :
    Continuous (fun X : ∀ b, Matrix (J b) (J b) ℂ ↦ Matrix.blockDiagonal' X) := by
  apply continuous_pi
  rintro ⟨b, i⟩
  apply continuous_pi
  rintro ⟨d, j⟩
  by_cases h : b = d
  · subst d
    simp only [Matrix.blockDiagonal'_apply_eq]
    fun_prop
  · simp only [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact continuous_const

theorem unitaryBlockGroupEquiv_symm_matrix (D : ∀ b, Matrix (J b) (J b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c)
    (g : unitaryWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma J ↦ c i.1)) (b : B) :
    (((unitaryBlockGroupEquiv D c hc).symm g b).val : Matrix (J b) (J b) ℂ) =
      Matrix.blockDiag' (g.val : Matrix (Sigma J) (Sigma J) ℂ) b := by
  have h : Matrix.blockDiagonal' (fun b ↦
      (((unitaryBlockGroupEquiv D c hc).symm g b).val : Matrix (J b) (J b) ℂ)) =
      (g.val : Matrix (Sigma J) (Sigma J) ℂ) :=
    congrArg (fun x : unitaryWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma J ↦ c i.1) ↦
      (x.val : Matrix (Sigma J) (Sigma J) ℂ)) ((unitaryBlockGroupEquiv D c hc).apply_symm_apply g)
  simpa only [Matrix.blockDiag'_blockDiagonal'] using congrArg (fun M ↦ Matrix.blockDiag' M b) h

def unitaryBlockGroupTopologicalEquiv (D : ∀ b, Matrix (J b) (J b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) :
    (∀ b, unitarySignatureGroup (D b)) ≃ₜ*
      unitaryWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma J ↦ c i.1) where
  __ := unitaryBlockGroupEquiv D c hc
  continuous_toFun := by
    apply continuous_matrix_subgroup_map _ _ (unitaryBlockGroupEquiv D c hc).map_inv
    change Continuous (fun g : ∀ b, unitarySignatureGroup (D b) ↦
      Matrix.blockDiagonal' (fun b ↦ ((g b).val : Matrix (J b) (J b) ℂ)))
    have h : Continuous (fun g : ∀ b, unitarySignatureGroup (D b) ↦
        fun b ↦ ((g b).val : Matrix (J b) (J b) ℂ)) :=
      continuous_pi (fun b ↦ (matrix_subgroup_val_continuous _).comp (continuous_apply b))
    exact (continuous_complex_blockDiagonal (J := J)).comp h
  continuous_invFun := by
    apply continuous_pi
    intro b
    apply continuous_matrix_subgroup_map _ _ (fun g ↦
      congrFun ((unitaryBlockGroupEquiv D c hc).symm.map_inv g) b)
    change Continuous (fun g : unitaryWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma J ↦ c i.1) ↦
      (((unitaryBlockGroupEquiv D c hc).symm g b).val : Matrix (J b) (J b) ℂ))
    simp_rw [unitaryBlockGroupEquiv_symm_matrix]
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun g : unitaryWeightedGroup (Matrix.blockDiagonal' D)
        (fun i : Sigma J ↦ c i.1) ↦ (g.val : Matrix (Sigma J) (Sigma J) ℂ) ⟨b, i⟩ ⟨b, j⟩)
    have hM : Continuous (fun g : unitaryWeightedGroup (Matrix.blockDiagonal' D)
        (fun i : Sigma J ↦ c i.1) ↦ (g.val : Matrix (Sigma J) (Sigma J) ℂ)) :=
      matrix_subgroup_val_continuous _
    have hrow : Continuous (fun g : unitaryWeightedGroup (Matrix.blockDiagonal' D)
        (fun i : Sigma J ↦ c i.1) ↦ (g.val : Matrix (Sigma J) (Sigma J) ℂ) ⟨b, i⟩) :=
      (continuous_apply (⟨b, i⟩ : Sigma J)).comp hM
    exact (continuous_apply (⟨b, j⟩ : Sigma J)).comp hrow

def orthogonalPositiveBlockGroupsTopologicalEquiv (D : ∀ b, Matrix (J b) (J b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (∀ b, unitarySignatureGroup (D b)) ≃ₜ*
      orthogonalWeightedGroup (Matrix.blockDiagonal' D) (fun i : Sigma J ↦ c i.1) :=
  (unitaryBlockGroupTopologicalEquiv D c hc).trans
    (unitaryWeightedGroupTopologicalEquiv _ _ (fun i ↦ hpos i.1))

end ClassicalFPP.SectionSix
