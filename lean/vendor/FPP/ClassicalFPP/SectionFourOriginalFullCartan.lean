import AlgebraicFPP.Symplectic.SignedSymplecticDiagonal
import ClassicalFPP.SectionFourOriginalCompactWeightData

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def complexSymplecticDiagonalCartan (I : Type*) [Fintype I] [DecidableEq I] :
    LieSubalgebra ℂ (LieAlgebra.Symplectic.sp I ℂ) where
  carrier := {X | X.val.IsDiag}
  add_mem' := fun hX hY ↦ hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' := fun z _ hX ↦ hX.smul z
  lie_mem' := fun {X Y} hX hY ↦ by
    change (⁅X.val, Y.val⁆ : Matrix (I ⊕ I) (I ⊕ I) ℂ).IsDiag
    rw [matrix_lie_eq_zero_of_isDiag hX hY]
    exact Matrix.isDiag_zero

private theorem signed_diagonal_separates {I : Type*} [DecidableEq I]
    {p q : I ⊕ I} (hpq : p ≠ q) :
    ∃ v : I → ℂ, nativeSignedDiagonal v p ≠ nativeSignedDiagonal v q := by
  rcases p with i | i <;> rcases q with j | j
  · have hij : i ≠ j := fun he ↦ hpq (congrArg Sum.inl he)
    exact ⟨Pi.single i 1, by simp [nativeSignedDiagonal, hij.symm]⟩
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases hij : i = j
    · subst j
      norm_num [nativeSignedDiagonal]
    · simp [nativeSignedDiagonal, Ne.symm hij]
  · refine ⟨Pi.single i 1, ?_⟩
    by_cases hij : i = j
    · subst j
      norm_num [nativeSignedDiagonal]
    · simp [nativeSignedDiagonal, Ne.symm hij]
  · have hij : i ≠ j := fun he ↦ hpq (congrArg Sum.inr he)
    exact ⟨Pi.single i 1, by simp [nativeSignedDiagonal, hij.symm]⟩

theorem complexSymplecticDiagonalCartan_isCartan (I : Type*) [Fintype I] [DecidableEq I] :
    (complexSymplecticDiagonalCartan I).IsCartanSubalgebra := by
  let a := complexSymplecticDiagonalCartan I
  letI : IsLieAbelian a := ⟨fun X Y ↦ Subtype.ext (Subtype.ext
    (matrix_lie_eq_zero_of_isDiag X.property Y.property))⟩
  refine ⟨inferInstance, le_antisymm ?_ a.le_normalizer⟩
  intro X hX p q hpq
  obtain ⟨v, hv⟩ := signed_diagonal_separates hpq
  let Y := symplecticLevi (Matrix.diagonal v)
  have hY : Y ∈ a := by
    change Y.val.IsDiag
    rw [symplecticLevi_diagonal_matrix]
    exact Matrix.isDiag_diagonal _
  have hYX : ((⁅Y, X⁆ : LieAlgebra.Symplectic.sp I ℂ)).val.IsDiag :=
    (a.mem_normalizer_iff' X).mp hX Y hY
  have hz := hYX hpq
  change ⁅Y.val, X.val⁆ p q = 0 at hz
  rw [symplecticLevi_diagonal_matrix, symplectic_diagonal_bracket] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hv)

private theorem cartan_comap_complex_equiv {V W : Type*}
    [LieRing V] [LieAlgebra ℂ V] [LieRing W] [LieAlgebra ℂ W]
    (E : V ≃ₗ⁅ℂ⁆ W) (a : LieSubalgebra ℂ W) [a.IsCartanSubalgebra] :
    (a.comap E.toLieHom).IsCartanSubalgebra := by
  let b := a.comap E.toLieHom
  have hm : b.map E.toLieHom = a := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      exact ⟨E.symm X, by simpa [b] using hX, E.apply_symm_apply X⟩
  let e : b ≃ₗ⁅ℂ⁆ a := E.ofSubalgebras b a hm
  have hn : LieRing.IsNilpotent b := e.injective.lieAlgebra_isNilpotent
  refine ⟨hn, le_antisymm ?_ b.le_normalizer⟩
  intro X hX
  have he : E X ∈ a.normalizer := by
    apply (a.mem_normalizer_iff _).mpr
    intro Y hY
    have hy : E.symm Y ∈ b := by simpa [b] using hY
    have hz := (b.mem_normalizer_iff X).mp hX (E.symm Y) hy
    change E ⁅X, E.symm Y⁆ ∈ a at hz
    rwa [E.map_lie, E.apply_symm_apply] at hz
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at he

private theorem diagonal_symplectic_eq_Levi {I : Type*} [Fintype I] [LinearOrder I]
    (X : LieAlgebra.Symplectic.sp I ℂ) (hX : X.val.IsDiag) :
    X = symplecticLevi (Matrix.diagonal X.val.toBlocks₁₁.diag) := by
  have hu : X.val.toBlocks₁₂ = 0 := by
    ext i j
    exact hX (by simp)
  have hl : X.val.toBlocks₂₁ = 0 := by
    ext i j
    exact hX (by simp)
  have ha : X.val.toBlocks₁₁.IsDiag := fun i j hij ↦ hX (by simpa using hij)
  exact (symplectic_compact_eq_Levi (I := I) X ⟨hu, hl⟩).trans
    (congrArg symplecticLevi (Matrix.IsDiag.diagonal_diag ha).symm)

variable (r : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "C" => originalNativeSymplecticMatrixCoordinates r
local notation "D" => originalNativeCompactLieEquiv r

/-- The full complex Cartan in the original symplectic Lie algebra. -/
def originalNativeFullCartan : LieSubalgebra ℂ g :=
  (complexSymplecticDiagonalCartan (Fin r)).comap (C).lie.toLieHom

instance originalNativeFullCartan_isCartan : (originalNativeFullCartan r).IsCartanSubalgebra := by
  letI := complexSymplecticDiagonalCartan_isCartan (Fin r)
  exact cartan_comap_complex_equiv (C).lie _

def originalNativeFullCartanCoordinates : originalNativeFullCartan r ≃ₗ[ℂ] (Fin r → ℂ) where
  toFun H := ((C).lie H.val).val.toBlocks₁₁.diag
  invFun z := ⟨(C).lie.symm (symplecticLevi (Matrix.diagonal z)), by
    change ((C).lie ((C).lie.symm (symplecticLevi (Matrix.diagonal z)))).val.IsDiag
    rw [(C).lie.apply_symm_apply, symplecticLevi_diagonal_matrix]
    exact Matrix.isDiag_diagonal _⟩
  left_inv H := by
    apply Subtype.ext
    apply (C).lie.injective
    change (C).lie ((C).lie.symm (symplecticLevi (Matrix.diagonal _))) = _
    rw [(C).lie.apply_symm_apply]
    exact (diagonal_symplectic_eq_Levi ((C).lie H.val) H.property).symm
  right_inv z := by
    change ((C).lie ((C).lie.symm (symplecticLevi (Matrix.diagonal z)))).val.toBlocks₁₁.diag = z
    rw [(C).lie.apply_symm_apply]
    exact Matrix.diag_diagonal z
  map_add' H T := by change ((C).lie (H.val + T.val)).val.toBlocks₁₁.diag = _; rw [map_add]; rfl
  map_smul' z H := by change ((C).lie (z • H.val)).val.toBlocks₁₁.diag = _; rw [map_smul]; rfl

theorem originalNativeFullCartan_matrix (H : originalNativeFullCartan r) :
    ((C).lie H.val).val =
      Matrix.diagonal (nativeSignedDiagonal (originalNativeFullCartanCoordinates r H)) :=
  (congrArg Subtype.val (diagonal_symplectic_eq_Levi ((C).lie H.val) H.property)).trans
    (symplecticLevi_diagonal_matrix _)

/-- The actual compact Cartan maps onto the full complex Cartan. -/
theorem originalNativeFullCartan_eq_compact :
    originalNativeFullCartan r = (originalNativeCompactCartan r).map (P).k.incl := by
  ext X
  constructor
  · intro hX
    let z := ((C).lie X).val.toBlocks₁₁.diag
    let T := (originalNativeCompactCartanCoordinates r).symm z
    have hT : (D) T.val = Matrix.diagonal z := (D).apply_symm_apply _
    have he : ((T.val : (P).k) : g) = X := by
      apply (C).lie.injective
      have hc := originalNativeCompactLieEquiv_coordinates r T.val
      have hd := congrArg symplecticLevi hT
      exact hc.trans (hd.trans (diagonal_symplectic_eq_Levi ((C).lie X) hX).symm)
    exact ⟨T.val, T.property, he⟩
  · rintro ⟨T, hT, rfl⟩
    change ((C).lie (T : g)).val.IsDiag
    have he := originalNativeCompactLieEquiv_coordinates r T
    have hd : (D) T = Matrix.diagonal ((D) T).diag := (Matrix.IsDiag.diagonal_diag hT).symm
    rw [he, hd, symplecticLevi_diagonal_matrix]
    exact Matrix.isDiag_diagonal _

theorem originalNativeParameterElement_mem_fullCartan (c : Fin r → ℝ) :
    originalNativeParameterElement r c ∈ originalNativeFullCartan r := by
  change ((C).lie (originalNativeParameterElement r c)).val.IsDiag
  rw [originalNativeParameterElement_coordinates, symplecticLevi_diagonal_matrix]
  exact Matrix.isDiag_diagonal _

theorem originalNativeFullCartanCoordinates_parameter (c : Fin r → ℝ) :
    originalNativeFullCartanCoordinates r
      ⟨originalNativeParameterElement r c, originalNativeParameterElement_mem_fullCartan r c⟩ =
        fun i ↦ (c i : ℂ) := by
  change ((C).lie (originalNativeParameterElement r c)).val.toBlocks₁₁.diag = _
  rw [originalNativeParameterElement_coordinates]
  exact Matrix.diag_diagonal _

end ClassicalFPP.SectionFour
