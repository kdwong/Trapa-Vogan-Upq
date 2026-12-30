import ClassicalFPP.SectionSixZeroRotation

/-! Orthogonal centralizers with a zero summand and an invertible summand. -/

noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {Z J : Type*} [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]

def zeroCentralizerLieHom (D₀ : Matrix Z Z ℝ) (D₁ T : Matrix J J ℝ) :
    (skewAdjointMatricesLieSubalgebra D₀ × orthogonalMatrixCentralizer D₁ T) →ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (Matrix.fromBlocks D₀ 0 0 D₁) (zeroRotationExtension T) where
  toFun X := ⟨Matrix.fromBlocks X.1.val 0 0 X.2.val,
    (blockDiagonal_skewAdjoint_iff D₀ X.1.val D₁ X.2.val).mpr
      ⟨X.1.property, X.2.property.1⟩, by
      change Matrix.fromBlocks 0 0 0 T * Matrix.fromBlocks X.1.val 0 0 X.2.val -
        Matrix.fromBlocks X.1.val 0 0 X.2.val * Matrix.fromBlocks 0 0 0 T = 0
      apply sub_eq_zero.mpr
      have hT : T * X.2.val = X.2.val * T :=
        sub_eq_zero.mp (show T * X.2.val - X.2.val * T = 0 from X.2.property.2)
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        zero_add, add_zero, hT]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp
  map_smul' a X := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp
  map_lie' {X Y} := by
    apply Subtype.ext
    change Matrix.fromBlocks (X.1.val * Y.1.val - Y.1.val * X.1.val) 0 0
      (X.2.val * Y.2.val - Y.2.val * X.2.val) =
        Matrix.fromBlocks X.1.val 0 0 X.2.val * Matrix.fromBlocks Y.1.val 0 0 Y.2.val -
          Matrix.fromBlocks Y.1.val 0 0 Y.2.val * Matrix.fromBlocks X.1.val 0 0 X.2.val
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
    ext (i | i) (j | j) <;> simp

theorem zeroCentralizerLieHom_bijective (D₀ : Matrix Z Z ℝ) (D₁ T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1) :
    Function.Bijective (zeroCentralizerLieHom D₀ D₁ T) := by
  constructor
  · intro X Y he
    have he' : Matrix.fromBlocks X.1.val 0 0 X.2.val =
        Matrix.fromBlocks Y.1.val 0 0 Y.2.val := congrArg Subtype.val he
    obtain ⟨h₀, _, _, h₁⟩ := Matrix.fromBlocks_inj.mp he'
    exact Prod.ext (Subtype.ext h₀) (Subtype.ext h₁)
  · intro X
    have hcomm : Commute X.val (zeroRotationExtension T) :=
      (sub_eq_zero.mp (show zeroRotationExtension T * X.val - X.val * zeroRotationExtension T = 0
        from X.property.2)).symm
    have hd := zeroRotationExtension_decomposition T S hTS hST X.val hcomm
    have hskew : X.val.toBlocks₁₁ ∈ skewAdjointMatricesLieSubalgebra D₀ ∧
        X.val.toBlocks₂₂ ∈ skewAdjointMatricesLieSubalgebra D₁ := by
      apply (blockDiagonal_skewAdjoint_iff D₀ _ D₁ _).mp
      rw [← hd]
      exact X.property.1
    have hT : X.val.toBlocks₂₂ ∈ realLieCentralizer T := by
      change T * X.val.toBlocks₂₂ - X.val.toBlocks₂₂ * T = 0
      exact sub_eq_zero.mpr
        ((commute_zeroRotationExtension_iff T S hTS hST X.val).mp hcomm).2.2.eq.symm
    exact ⟨(⟨X.val.toBlocks₁₁, hskew.1⟩, ⟨X.val.toBlocks₂₂, hskew.2, hT⟩),
      Subtype.ext hd.symm⟩

def zeroCentralizerLieEquiv (D₀ : Matrix Z Z ℝ) (D₁ T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1) :
    (skewAdjointMatricesLieSubalgebra D₀ × orthogonalMatrixCentralizer D₁ T) ≃ₗ⁅ℝ⁆
      orthogonalMatrixCentralizer (Matrix.fromBlocks D₀ 0 0 D₁) (zeroRotationExtension T) :=
  LieEquiv.ofBijective (zeroCentralizerLieHom D₀ D₁ T)
    (zeroCentralizerLieHom_bijective D₀ D₁ T S hTS hST)

theorem zeroCentralizerLieEquiv_apply (D₀ : Matrix Z Z ℝ) (D₁ T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1)
    (X : skewAdjointMatricesLieSubalgebra D₀ × orthogonalMatrixCentralizer D₁ T) :
    (zeroCentralizerLieEquiv D₀ D₁ T S hTS hST X).val =
      Matrix.fromBlocks X.1.val 0 0 X.2.val := rfl

def orthogonalMatrixCentralizerGroup (D T : Matrix J J ℝ) : Subgroup (Matrix J J ℝ)ˣ :=
  starFormPreservingUnits D ⊓ unitsCentralizer T

def realBlockDiagonalUnitsHom :
    ((Matrix Z Z ℝ)ˣ × (Matrix J J ℝ)ˣ) →* (Matrix (Z ⊕ J) (Z ⊕ J) ℝ)ˣ where
  toFun g :=
    { val := Matrix.fromBlocks (g.1 : Matrix Z Z ℝ) 0 0 (g.2 : Matrix J J ℝ)
      inv := Matrix.fromBlocks (↑g.1⁻¹ : Matrix Z Z ℝ) 0 0 (↑g.2⁻¹ : Matrix J J ℝ)
      val_inv := by
        simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          zero_add, add_zero, Units.mul_inv, Matrix.fromBlocks_one]
      inv_val := by
        simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          zero_add, add_zero, Units.inv_mul, Matrix.fromBlocks_one] }
  map_one' := Units.ext Matrix.fromBlocks_one
  map_mul' g h := by
    apply Units.ext
    simp only [Units.val_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      zero_add, add_zero]
    rfl

def zeroCentralizerGroupHom (D₀ : Matrix Z Z ℝ) (D₁ T : Matrix J J ℝ) :
    (starFormPreservingUnits D₀ × orthogonalMatrixCentralizerGroup D₁ T) →*
      orthogonalMatrixCentralizerGroup (Matrix.fromBlocks D₀ 0 0 D₁) (zeroRotationExtension T) where
  toFun g := ⟨realBlockDiagonalUnitsHom (g.1.val, g.2.val),
    (blockDiagonal_preserves_form_iff D₀ (g.1.val : Matrix Z Z ℝ) D₁
      (g.2.val : Matrix J J ℝ)).mpr ⟨g.1.property, g.2.property.1⟩, by
      change Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0 (g.2.val : Matrix J J ℝ) *
          Matrix.fromBlocks 0 0 0 T = Matrix.fromBlocks 0 0 0 T *
          Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0 (g.2.val : Matrix J J ℝ)
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        zero_add, add_zero, g.2.property.2.eq]⟩
  map_one' := Subtype.ext realBlockDiagonalUnitsHom.map_one
  map_mul' g h := Subtype.ext (realBlockDiagonalUnitsHom.map_mul (g.1.val, g.2.val) (h.1.val, h.2.val))

theorem zeroCentralizerGroupHom_bijective (D₀ : Matrix Z Z ℝ) (D₁ T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1) :
    Function.Bijective (zeroCentralizerGroupHom D₀ D₁ T) := by
  constructor
  · intro g h he
    have he' : Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0 (g.2.val : Matrix J J ℝ) =
        Matrix.fromBlocks (h.1.val : Matrix Z Z ℝ) 0 0 (h.2.val : Matrix J J ℝ) :=
      congrArg (fun a ↦ (a.val : Matrix (Z ⊕ J) (Z ⊕ J) ℝ)) he
    obtain ⟨h₀, _, _, h₁⟩ := Matrix.fromBlocks_inj.mp he'
    exact Prod.ext (Subtype.ext (Units.ext h₀)) (Subtype.ext (Units.ext h₁))
  · intro g
    let A := (g.val : Matrix (Z ⊕ J) (Z ⊕ J) ℝ).toBlocks₁₁
    let E := (g.val : Matrix (Z ⊕ J) (Z ⊕ J) ℝ).toBlocks₂₂
    let B' := (↑g.val⁻¹ : Matrix (Z ⊕ J) (Z ⊕ J) ℝ).toBlocks₁₁
    let F := (↑g.val⁻¹ : Matrix (Z ⊕ J) (Z ⊕ J) ℝ).toBlocks₂₂
    have hd := zeroRotationExtension_decomposition T S hTS hST
      (g.val : Matrix (Z ⊕ J) (Z ⊕ J) ℝ) g.property.2
    have hi := zeroRotationExtension_decomposition T S hTS hST
      (↑g.val⁻¹ : Matrix (Z ⊕ J) (Z ⊕ J) ℝ) g.property.2.units_inv_left
    have hright : Matrix.fromBlocks (A * B') 0 0 (E * F) = 1 := by
      have he := g.val.mul_inv
      rw [hd, hi, Matrix.fromBlocks_multiply] at he
      simpa only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using he
    have hleft : Matrix.fromBlocks (B' * A) 0 0 (F * E) = 1 := by
      have he := g.val.inv_mul
      rw [hi, hd, Matrix.fromBlocks_multiply] at he
      simpa only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using he
    rw [← Matrix.fromBlocks_one] at hright hleft
    have hAB : A * B' = 1 := by
      simpa only [Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hright
    have hEF : E * F = 1 := by
      simpa only [Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hright
    have hBA : B' * A = 1 := by
      simpa only [Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ hleft
    have hFE : F * E = 1 := by
      simpa only [Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ hleft
    let a : (Matrix Z Z ℝ)ˣ := ⟨A, B', hAB, hBA⟩
    let e : (Matrix J J ℝ)ˣ := ⟨E, F, hEF, hFE⟩
    have hform : Aᵀ * D₀ * A = D₀ ∧ Eᵀ * D₁ * E = D₁ := by
      apply (blockDiagonal_preserves_form_iff D₀ A D₁ E).mp
      rw [← hd]
      exact g.property.1
    have heT : Commute E T :=
      ((commute_zeroRotationExtension_iff T S hTS hST _).mp g.property.2).2.2
    exact ⟨(⟨a, hform.1⟩, ⟨e, hform.2, heT⟩), Subtype.ext (Units.ext hd.symm)⟩

def zeroCentralizerGroupEquiv (D₀ : Matrix Z Z ℝ) (D₁ T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1) :
    (starFormPreservingUnits D₀ × orthogonalMatrixCentralizerGroup D₁ T) ≃*
      orthogonalMatrixCentralizerGroup (Matrix.fromBlocks D₀ 0 0 D₁) (zeroRotationExtension T) :=
  MulEquiv.ofBijective (zeroCentralizerGroupHom D₀ D₁ T)
    (zeroCentralizerGroupHom_bijective D₀ D₁ T S hTS hST)

theorem zeroCentralizerGroupEquiv_apply (D₀ : Matrix Z Z ℝ) (D₁ T S : Matrix J J ℝ)
    (hTS : T * S = 1) (hST : S * T = 1)
    (g : starFormPreservingUnits D₀ × orthogonalMatrixCentralizerGroup D₁ T) :
    ((zeroCentralizerGroupEquiv D₀ D₁ T S hTS hST g).val : Matrix (Z ⊕ J) (Z ⊕ J) ℝ) =
      Matrix.fromBlocks (g.1.val : Matrix Z Z ℝ) 0 0 (g.2.val : Matrix J J ℝ) := rfl

end ClassicalFPP.SectionSix
