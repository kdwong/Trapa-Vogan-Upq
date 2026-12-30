import ClassicalFPP.SectionSixWeightedUnitary

/-! Unitary factors on the distinct positive rotation levels. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance] LieRing.ofAssociativeRing

variable {B : Type*} [Fintype B] [DecidableEq B]
  {I : B → Type*} [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]

instance unitaryBlockProductLieRing (D : ∀ b, Matrix (I b) (I b) ℝ) :
    LieRing (∀ b, unitarySignatureLie (D b)) where
  bracket X Y b := ⁅X b, Y b⁆
  add_lie X Y Z := funext (fun b ↦ add_lie (X b) (Y b) (Z b))
  lie_add X Y Z := funext (fun b ↦ lie_add (X b) (Y b) (Z b))
  lie_self X := funext (fun b ↦ lie_self (X b))
  leibniz_lie X Y Z := funext (fun b ↦ leibniz_lie (X b) (Y b) (Z b))

instance unitaryBlockProductLieAlgebra (D : ∀ b, Matrix (I b) (I b) ℝ) :
    LieAlgebra ℝ (∀ b, unitarySignatureLie (D b)) where
  lie_smul a X Y := funext (fun b ↦ lie_smul a (X b) (Y b))

theorem unitary_blockDiagonal_iff (D : ∀ b, Matrix (I b) (I b) ℝ)
    (X : ∀ b, Matrix (I b) (I b) ℂ) :
    Matrix.blockDiagonal' X ∈ unitarySignatureLie (Matrix.blockDiagonal' D) ↔
      ∀ b, X b ∈ unitarySignatureLie (D b) := by
  simp only [mem_unitarySignatureLie_iff]
  rw [Matrix.blockDiagonal'_map _ _ (map_zero (algebraMap ℝ ℂ))]
  change (Matrix.blockDiagonal' X)ᴴ * _ + _ * Matrix.blockDiagonal' X = 0 ↔ _
  rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
  rw [← Matrix.blockDiagonal'_zero, Matrix.blockDiagonal'_inj]
  exact funext_iff

theorem blockDiagonal_mem_complexDiagonalCentralizer (c : B → ℝ)
    (X : ∀ b, Matrix (I b) (I b) ℂ) :
    Matrix.blockDiagonal' X ∈ complexDiagonalCentralizer (fun i : Sigma I ↦ c i.1) := by
  rw [mem_complexDiagonalCentralizer_iff]
  intro ⟨b, i⟩ ⟨d, j⟩ h
  exact Matrix.blockDiagonal'_apply_ne X i j (fun he ↦ h (congrArg c he))

theorem complexDiagonalCentralizer_eq_blockDiagonal (c : B → ℝ)
    (hc : Function.Injective c) (X : Matrix (Sigma I) (Sigma I) ℂ)
    (hX : X ∈ complexDiagonalCentralizer (fun i : Sigma I ↦ c i.1)) :
    X = Matrix.blockDiagonal' (Matrix.blockDiag' X) := by
  ext ⟨b, i⟩ ⟨d, j⟩
  by_cases h : b = d
  · subst d
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    exact (mem_complexDiagonalCentralizer_iff _ X).mp hX ⟨b, i⟩ ⟨d, j⟩
      (fun he ↦ h (hc he))

def unitaryBlocksHom (D : ∀ b, Matrix (I b) (I b) ℝ) (c : B → ℝ) :
    (∀ b, unitarySignatureLie (D b)) →ₗ⁅ℝ⁆
      unitaryWeightedCentralizer (Matrix.blockDiagonal' D) (fun i : Sigma I ↦ c i.1) where
  toFun X := ⟨Matrix.blockDiagonal' (fun b ↦ (X b).val),
    (unitary_blockDiagonal_iff D _).mpr (fun b ↦ (X b).property),
    blockDiagonal_mem_complexDiagonalCentralizer c _⟩
  map_add' X Y := by
    apply Subtype.ext
    change Matrix.blockDiagonal' ((fun b ↦ (X b).val) + (fun b ↦ (Y b).val)) = _
    exact Matrix.blockDiagonal'_add (fun b ↦ (X b).val) (fun b ↦ (Y b).val)
  map_smul' a X := by
    apply Subtype.ext
    change Matrix.blockDiagonal' (a • (fun b ↦ (X b).val)) =
      a • Matrix.blockDiagonal' (fun b ↦ (X b).val)
    exact Matrix.blockDiagonal'_smul a (fun b ↦ (X b).val)
  map_lie' {X Y} := by
    apply Subtype.ext
    change Matrix.blockDiagonal' (fun b ↦ (X b).val * (Y b).val - (Y b).val * (X b).val) =
      Matrix.blockDiagonal' (fun b ↦ (X b).val) * Matrix.blockDiagonal' (fun b ↦ (Y b).val) -
        Matrix.blockDiagonal' (fun b ↦ (Y b).val) * Matrix.blockDiagonal' (fun b ↦ (X b).val)
    rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_sub]
    rfl

theorem unitaryBlocksHom_bijective (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) : Function.Bijective (unitaryBlocksHom D c) := by
  constructor
  · intro X Y he
    have he' : Matrix.blockDiagonal' (fun b ↦ (X b).val) =
        Matrix.blockDiagonal' (fun b ↦ (Y b).val) := congrArg Subtype.val he
    have h := Matrix.blockDiagonal'_injective he'
    funext b
    exact Subtype.ext (congrFun h b)
  · intro X
    have he := complexDiagonalCentralizer_eq_blockDiagonal c hc X.val X.property.2
    have hu : ∀ b, Matrix.blockDiag' X.val b ∈ unitarySignatureLie (D b) := by
      apply (unitary_blockDiagonal_iff D _).mp
      rw [← he]
      exact X.property.1
    exact ⟨fun b ↦ ⟨Matrix.blockDiag' X.val b, hu b⟩, Subtype.ext he.symm⟩

def unitaryBlockFactorsEquiv (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) :
    (∀ b, unitarySignatureLie (D b)) ≃ₗ⁅ℝ⁆
      unitaryWeightedCentralizer (Matrix.blockDiagonal' D) (fun i : Sigma I ↦ c i.1) :=
  LieEquiv.ofBijective (unitaryBlocksHom D c) (unitaryBlocksHom_bijective D c hc)

theorem unitaryBlockFactorsEquiv_apply (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (X : ∀ b, unitarySignatureLie (D b)) :
    (unitaryBlockFactorsEquiv D c hc X).val = Matrix.blockDiagonal' (fun b ↦ (X b).val) := rfl

def orthogonalPositiveBlocksEquiv (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b) :
    (∀ b, unitarySignatureLie (D b)) ≃ₗ⁅ℝ⁆
      orthogonalWeightedCentralizer (Matrix.blockDiagonal' D) (fun i : Sigma I ↦ c i.1) :=
  (unitaryBlockFactorsEquiv D c hc).trans
    (unitaryWeightedCentralizerEquiv _ _ (fun i ↦ hpos i.1))

theorem orthogonalPositiveBlocksEquiv_apply (D : ∀ b, Matrix (I b) (I b) ℝ)
    (c : B → ℝ) (hc : Function.Injective c) (hpos : ∀ b, 0 < c b)
    (X : ∀ b, unitarySignatureLie (D b)) :
    (orthogonalPositiveBlocksEquiv D c hc hpos X).val =
      complexMatrixRealification (Matrix.blockDiagonal' (fun b ↦ (X b).val)) := rfl

end ClassicalFPP.SectionSix
