import ClassicalFPP.SectionSixFullCentralizer

/-! Canonical zero and positive level coordinates for a nonnegative rotation. -/

noncomputable section
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {A Q : Type*} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]

def rotationPositiveLevels (c : Q → ℝ) : Finset ℝ := (Finset.univ.image c).filter (0 < ·)

abbrev RotationPositiveLevel (c : Q → ℝ) := {v : ℝ // v ∈ rotationPositiveLevels c}
abbrev RotationLevelIndex (c : Q → ℝ) (b : RotationPositiveLevel c) := {q : Q // c q = b.val}
abbrev RotationPositiveIndex (c : Q → ℝ) := Sigma (RotationLevelIndex c)
abbrev RotationZeroIndex (c : Q → ℝ) := {q : Q // c q = 0}
abbrev RotationZeroSpaceIndex (A : Type*) (c : Q → ℝ) :=
  A ⊕ (RotationZeroIndex c ⊕ RotationZeroIndex c)
abbrev RotationNormalIndex (A : Type*) (c : Q → ℝ) :=
  RotationZeroSpaceIndex A c ⊕ (RotationPositiveIndex c ⊕ RotationPositiveIndex c)

instance rotationPositiveLevelFintype (c : Q → ℝ) : Fintype (RotationPositiveLevel c) :=
  inferInstanceAs (Fintype {v : ℝ // v ∈ rotationPositiveLevels c})

instance rotationLevelIndexFintype (c : Q → ℝ) (b : RotationPositiveLevel c) :
    Fintype (RotationLevelIndex c b) := Fintype.ofFinite _

theorem rotationPositiveLevel_pos (c : Q → ℝ) (b : RotationPositiveLevel c) : 0 < b.val :=
  (Finset.mem_filter.mp b.property).2

theorem rotationZeroIndex_value (c : Q → ℝ) (z : RotationZeroIndex c) : c z.val = 0 := z.property

theorem rotationPositiveIndex_value (c : Q → ℝ) (p : RotationPositiveIndex c) :
    c p.2.val = p.1.val := p.2.property

theorem rotationPositiveIndex_val_injective (c : Q → ℝ) :
    Function.Injective (fun p : RotationPositiveIndex c ↦ p.2.val) := by
  rintro ⟨b, ⟨i, hi⟩⟩ ⟨d, ⟨j, hj⟩⟩ he
  dsimp at he
  subst j
  have hb : b = d := Subtype.ext (hi.symm.trans hj)
  subst d
  rfl

theorem rotationZero_ne_positive (c : Q → ℝ) (z : RotationZeroIndex c)
    (p : RotationPositiveIndex c) : z.val ≠ p.2.val := by
  intro he
  have hp := rotationPositiveLevel_pos c p.1
  have hz : p.1.val = 0 := by rw [← p.2.property, ← he, z.property]
  exact (ne_of_gt hp) hz

def rotationNormalIndexMap (c : Q → ℝ) : RotationNormalIndex A c → A ⊕ (Q ⊕ Q)
  | .inl (.inl a) => .inl a
  | .inl (.inr (.inl z)) => .inr (.inl z.val)
  | .inl (.inr (.inr z)) => .inr (.inr z.val)
  | .inr (.inl p) => .inr (.inl p.2.val)
  | .inr (.inr p) => .inr (.inr p.2.val)

theorem rotationNormalIndexMap_injective (c : Q → ℝ) :
    Function.Injective (rotationNormalIndexMap (A := A) c) := by
  intro i j he
  rcases i with (a | (z | z)) | (p | p)
  all_goals rcases j with (a' | (z' | z')) | (p' | p')
  all_goals simp only [rotationNormalIndexMap, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl] at he ⊢
  all_goals first
    | exact he
    | contradiction
    | exact Subtype.ext he
    | exact rotationPositiveIndex_val_injective c he
    | exact False.elim (rotationZero_ne_positive c _ _ he)
    | exact False.elim (rotationZero_ne_positive c _ _ he.symm)

theorem rotationNormalIndexMap_surjective (c : Q → ℝ) (hc : ∀ q, 0 ≤ c q) :
    Function.Surjective (rotationNormalIndexMap (A := A) c) := by
  rintro (a | q | q)
  · exact ⟨.inl (.inl a), rfl⟩
  · by_cases hz : c q = 0
    · exact ⟨.inl (.inr (.inl ⟨q, hz⟩)), rfl⟩
    · have hp : 0 < c q := lt_of_le_of_ne (hc q) (Ne.symm hz)
      let b : RotationPositiveLevel c := ⟨c q, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, hp⟩⟩
      exact ⟨.inr (.inl ⟨b, ⟨q, rfl⟩⟩), rfl⟩
  · by_cases hz : c q = 0
    · exact ⟨.inl (.inr (.inr ⟨q, hz⟩)), rfl⟩
    · have hp : 0 < c q := lt_of_le_of_ne (hc q) (Ne.symm hz)
      let b : RotationPositiveLevel c := ⟨c q, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, hp⟩⟩
      exact ⟨.inr (.inr ⟨b, ⟨q, rfl⟩⟩), rfl⟩

def rotationNormalIndexEquiv (c : Q → ℝ) (hc : ∀ q, 0 ≤ c q) :
    RotationNormalIndex A c ≃ A ⊕ (Q ⊕ Q) :=
  Equiv.ofBijective (rotationNormalIndexMap c)
    ⟨rotationNormalIndexMap_injective c, rotationNormalIndexMap_surjective c hc⟩

theorem rotation_operator_normal_coordinates (c : Q → ℝ) :
    (zeroRotationExtension (Z := A) (weightedRotation c)).submatrix
      (rotationNormalIndexMap c) (rotationNormalIndexMap c) =
      fullRotationOperator (Z := RotationZeroSpaceIndex A c)
        (I := RotationLevelIndex c) (fun b : RotationPositiveLevel c ↦ b.val) := by
  ext i j
  rcases i with (a | (z | z)) | (p | p)
  all_goals rcases j with (a' | (z' | z')) | (p' | p')
  all_goals simp [Matrix.submatrix_apply, rotationNormalIndexMap, zeroRotationExtension,
    fullRotationOperator, weightedRotation, Matrix.diagonal_apply,
    rotationZero_ne_positive, ne_comm, rotationZeroIndex_value,
    (rotationPositiveIndex_val_injective c).eq_iff, rotationPositiveIndex_value]

def rotationZeroForm (c : Q → ℝ) (D₀ : Matrix A A ℝ) (d : Q → ℝ) :
    Matrix (RotationZeroSpaceIndex A c) (RotationZeroSpaceIndex A c) ℝ :=
  Matrix.fromBlocks D₀ 0 0 (doubledRealForm (Matrix.diagonal (fun z : RotationZeroIndex c ↦ d z.val)))

def rotationLevelForm (c : Q → ℝ) (d : Q → ℝ) (b : RotationPositiveLevel c) :
    Matrix (RotationLevelIndex c b) (RotationLevelIndex c b) ℝ :=
  Matrix.diagonal (fun q ↦ d q.val)

theorem rotation_form_normal_coordinates (c : Q → ℝ) (D₀ : Matrix A A ℝ) (d : Q → ℝ) :
    (Matrix.fromBlocks D₀ 0 0 (doubledRealForm (Matrix.diagonal d))).submatrix
      (rotationNormalIndexMap c) (rotationNormalIndexMap c) =
      fullRotationForm (rotationZeroForm c D₀ d) (rotationLevelForm c d) := by
  have hb : Matrix.blockDiagonal' (rotationLevelForm c d) =
      Matrix.diagonal (fun p : RotationPositiveIndex c ↦ d p.2.val) :=
    Matrix.blockDiagonal'_diagonal _
  rw [fullRotationForm, hb]
  ext i j
  rcases i with (a | (z | z)) | (p | p)
  all_goals rcases j with (a' | (z' | z')) | (p' | p')
  all_goals simp [Matrix.submatrix_apply, rotationNormalIndexMap, rotationZeroForm,
    doubledRealForm, Matrix.diagonal_apply, rotationZero_ne_positive, ne_comm,
    Subtype.ext_iff, (rotationPositiveIndex_val_injective c).eq_iff]

end ClassicalFPP.SectionSix
