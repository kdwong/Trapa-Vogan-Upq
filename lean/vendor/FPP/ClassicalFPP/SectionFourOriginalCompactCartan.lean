import ClassicalFPP.SectionFourOriginalContentGrading
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
import ClassicalFPP.SectionFourDiagonalLie

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- The diagonal Cartan of the complex general linear Lie algebra. -/
def complexDiagonalMatrixCartan (I : Type*) [Fintype I] [DecidableEq I] :
    LieSubalgebra ℂ (Matrix I I ℂ) where
  carrier := {X | X.IsDiag}
  add_mem' := fun hX hY ↦ hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun z _ hX ↦ hX.smul z
  lie_mem' := fun hX hY ↦ (matrix_lie_eq_zero_of_isDiag hX hY).symm ▸ Matrix.isDiag_zero

private theorem diagonal_bracket_entry {I : Type*} [Fintype I] [DecidableEq I]
    (H : complexDiagonalMatrixCartan I) (X : Matrix I I ℂ) (i j : I) :
    ⁅H.val, X⁆ i j = (H.val i i - H.val j j) * X i j := by
  have hd : H.val = Matrix.diagonal H.val.diag := (Matrix.IsDiag.diagonal_diag H.property).symm
  change (H.val * X - X * H.val) i j = _
  rw [hd, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

theorem complexDiagonalMatrixCartan_isCartan (I : Type*) [Fintype I] [DecidableEq I] :
    (complexDiagonalMatrixCartan I).IsCartanSubalgebra := by
  let h := complexDiagonalMatrixCartan I
  letI : IsLieAbelian h := ⟨fun H D ↦ Subtype.ext
    (matrix_lie_eq_zero_of_isDiag H.property D.property)⟩
  refine ⟨inferInstance, le_antisymm ?_ h.le_normalizer⟩
  intro X hX
  change X.IsDiag
  intro i j hij
  let D : h := ⟨Matrix.diagonal (Pi.single i 1), Matrix.isDiag_diagonal _⟩
  have hXD : ⁅D.val, X⁆ ∈ h := (h.mem_normalizer_iff' X).mp hX D.val D.property
  have hz : ⁅D.val, X⁆ i j = 0 := hXD hij
  rw [diagonal_bracket_entry] at hz
  simpa [D, Pi.single_eq_of_ne hij.symm] using hz

private theorem complex_diagonal_comap_isCartan {I V : Type*}
    [Fintype I] [DecidableEq I] [LieRing V] [LieAlgebra ℂ V]
    (E : V ≃ₗ⁅ℂ⁆ Matrix I I ℂ) :
    ((complexDiagonalMatrixCartan I).comap E.toLieHom).IsCartanSubalgebra := by
  let a := complexDiagonalMatrixCartan I
  let h := a.comap E.toLieHom
  letI := complexDiagonalMatrixCartan_isCartan I
  have hm : h.map E.toLieHom = a := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      exact ⟨E.symm X, by simpa [h] using hX, E.apply_symm_apply X⟩
  let e : h ≃ₗ⁅ℂ⁆ a := E.ofSubalgebras h a hm
  have hn : LieRing.IsNilpotent h := e.injective.lieAlgebra_isNilpotent
  refine ⟨hn, le_antisymm ?_ h.le_normalizer⟩
  intro X hX
  have he : E X ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro Y hY
    have hy : E.symm Y ∈ h := by simpa [h] using hY
    have hz := (h.mem_normalizer_iff X).mp hX (E.symm Y) hy
    change E ⁅X, E.symm Y⁆ ∈ a at hz
    rwa [E.map_lie, E.apply_symm_apply] at hz
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at he

variable (r : ℕ)
local notation "P" => originalSymplecticCartanPair r
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local instance : IsKilling ℝ spR := Langlands.RealCoveringGroups.isKilling_sp

private theorem original_theta_matrix (X : ℂ ⊗[ℝ] spR) :
    (symplecticComplexification (complexificationLieEquiv (P).theta X)).val =
      -(symplecticComplexification X).val.transpose :=
  symplecticComplexification_theta _ (fun _ ↦ rfl) X

/-- The actual compact Lie algebra in the native defining coordinates. -/
def originalNativeCompactLieEquiv : (P).k ≃ₗ⁅ℂ⁆ M :=
  (symplecticOriginalCompactLieEquiv symplecticComplexification (original_theta_matrix r)).trans
    symplecticPhaseMatrixLieEquiv

theorem originalNativeCompactLieEquiv_coordinates (X : (P).k) :
    (originalNativeSymplecticMatrixCoordinates r).lie X.val =
      symplecticLevi (originalNativeCompactLieEquiv r X) := by
  have h := symplectic_compact_eq_Levi
    (symplecticCartanLieCoordinates symplecticComplexification X.val)
      ((symplecticCartanLieCoordinates_compact symplecticComplexification
        (original_theta_matrix r) X.val).mp X.property)
  change symplecticPhaseLieEquiv
    (symplecticCartanLieCoordinates symplecticComplexification X.val) = _
  exact (congrArg symplecticPhaseLieEquiv h).trans
    (symplecticPhaseLieEquiv_Levi _)

/-- The diagonal compact Cartan in the original symplectic Cartan pair. -/
def originalNativeCompactCartan : LieSubalgebra ℂ (P).k :=
  (complexDiagonalMatrixCartan (Fin r)).comap (originalNativeCompactLieEquiv r).toLieHom

instance originalNativeCompactCartan_isCartan :
    (originalNativeCompactCartan r).IsCartanSubalgebra := by
  exact complex_diagonal_comap_isCartan (originalNativeCompactLieEquiv r)

/-- Diagonal weights on the actual original compact Cartan. -/
def originalNativeCompactCartanCoordinates :
    originalNativeCompactCartan r ≃ₗ[ℂ] (Fin r → ℂ) where
  toFun H := (originalNativeCompactLieEquiv r H.val).diag
  invFun z := ⟨(originalNativeCompactLieEquiv r).symm (Matrix.diagonal z), by
    change ((originalNativeCompactLieEquiv r)
      ((originalNativeCompactLieEquiv r).symm (Matrix.diagonal z))).IsDiag
    rw [(originalNativeCompactLieEquiv r).apply_symm_apply]
    exact Matrix.isDiag_diagonal _⟩
  left_inv H := by
    apply Subtype.ext
    apply (originalNativeCompactLieEquiv r).injective
    change (originalNativeCompactLieEquiv r)
      ((originalNativeCompactLieEquiv r).symm
        (Matrix.diagonal (originalNativeCompactLieEquiv r H.val).diag)) = _
    rw [(originalNativeCompactLieEquiv r).apply_symm_apply]
    exact Matrix.IsDiag.diagonal_diag H.property
  right_inv z := by
    change ((originalNativeCompactLieEquiv r)
      ((originalNativeCompactLieEquiv r).symm (Matrix.diagonal z))).diag = z
    rw [(originalNativeCompactLieEquiv r).apply_symm_apply, Matrix.diag_diagonal]
  map_add' H T := by change ((originalNativeCompactLieEquiv r) (H.val + T.val)).diag = _; rw [map_add]; rfl
  map_smul' z H := by change ((originalNativeCompactLieEquiv r) (z • H.val)).diag = _; rw [map_smul]; rfl

theorem originalNativeCompactLieEquiv_parameter (c : Fin r → ℝ) :
    originalNativeCompactLieEquiv r
      ⟨originalNativeParameterElement r c, originalNativeParameterElement_compact r c⟩ =
        Matrix.diagonal (fun i ↦ (c i : ℂ)) := by
  have h := (originalNativeCompactLieEquiv_coordinates r
    ⟨originalNativeParameterElement r c, originalNativeParameterElement_compact r c⟩).symm.trans
      (originalNativeParameterElement_coordinates r c)
  exact congrArg (fun X : LieAlgebra.Symplectic.sp (Fin r) ℂ ↦ X.val.toBlocks₁₁) h

theorem originalNativeParameterElement_mem_compactCartan (c : Fin r → ℝ) :
    (⟨originalNativeParameterElement r c, originalNativeParameterElement_compact r c⟩ : (P).k) ∈
      originalNativeCompactCartan r := by
  change (originalNativeCompactLieEquiv r
    ⟨originalNativeParameterElement r c, originalNativeParameterElement_compact r c⟩).IsDiag
  rw [originalNativeCompactLieEquiv_parameter]
  exact Matrix.isDiag_diagonal _

end ClassicalFPP.SectionFour
