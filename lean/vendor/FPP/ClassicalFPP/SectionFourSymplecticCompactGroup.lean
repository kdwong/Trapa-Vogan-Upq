import ClassicalFPP.SectionFourSymplecticCartan

/-! The complex orthogonal symplectic group in its actual matrix coordinates. -/

noncomputable section
open Matrix

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

variable {I : Type*} [Fintype I] [LinearOrder I]

local notation "N" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "Sp" => Matrix.symplecticGroup I ℂ
local notation "GL" => Matrix.GeneralLinearGroup I ℂ

/-- The centralizer description of the complex orthogonal symplectic group. -/
def symplecticComplexCompact : Subgroup Sp :=
  Subgroup.centralizer {SymplecticGroup.symJ I ℂ}

local notation "KC" => symplecticComplexCompact (I := I)

/-- The defining equations are exactly the complex orthogonal equations
inside the symplectic group. -/
theorem mem_symplecticComplexCompact_iff (g : Sp) :
    g ∈ KC ↔ g.val.transpose * g.val = 1 := by
  rw [symplecticComplexCompact, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro hg
    have hcomm : g.val * Matrix.J I ℂ = Matrix.J I ℂ * g.val := congrArg Subtype.val hg
    have hform := SymplecticGroup.mem_iff'.mp g.property
    have hJ : Matrix.J I ℂ * (-Matrix.J I ℂ) = 1 := by
      rw [Matrix.mul_neg, Matrix.J_squared, neg_neg]
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc] at hform
    have h := congrArg (fun X : N ↦ X * (-Matrix.J I ℂ)) hform
    rwa [Matrix.mul_assoc, hJ, Matrix.mul_one] at h
  · intro hg
    apply Subtype.ext
    have hp := SymplecticGroup.mem_iff.mp g.property
    have h := congrArg (fun X : N ↦ X * g.val) hp
    rwa [Matrix.mul_assoc (g.val * Matrix.J I ℂ), hg, Matrix.mul_one] at h

def symplecticCayleyElement : Sp :=
  ⟨symplecticCayleyMatrix I, SymplecticGroup.mem_iff'.mpr symplecticCayley_preserves_form⟩

/-- The same proved symplectic change of coordinates at the group level. -/
def symplecticCayleyGroup : Sp ≃* Sp :=
  MulAut.conj (symplecticCayleyElement (I := I))⁻¹

theorem symplecticCayleyGroup_apply (g : Sp) :
    (symplecticCayleyGroup g).val =
      symplecticCayleyInverse I * g.val * symplecticCayleyMatrix I := by
  change (symplecticCayleyElement⁻¹ * g * (symplecticCayleyElement⁻¹)⁻¹).val = _
  rw [inv_inv]
  change (symplecticCayleyElement⁻¹).val * g.val * symplecticCayleyMatrix I = _
  rw [SymplecticGroup.coe_inv']
  exact congrArg (fun X : N ↦ X * g.val * symplecticCayleyMatrix I)
    symplecticCayley_nonsing_inv

theorem symplecticCayleyGroup_J :
    (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val =
      Complex.I • symplecticBlockGrading I := by
  rw [symplecticCayleyGroup_apply]
  exact symplecticCayley_diagonalizes_J

def symplecticCompactConjugate : KC →* Sp :=
  symplecticCayleyGroup.toMonoidHom.comp (KC).subtype

private theorem blockGrading_square :
    symplecticBlockGrading I * symplecticBlockGrading I = 1 := by
  simp [symplecticBlockGrading, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]

theorem symplecticCompactConjugate_offDiagonal (g : KC) :
    (symplecticCompactConjugate g).val.toBlocks₁₂ = 0 ∧
      (symplecticCompactConjugate g).val.toBlocks₂₁ = 0 := by
  have hc : (g : Sp) * SymplecticGroup.symJ I ℂ =
      SymplecticGroup.symJ I ℂ * (g : Sp) :=
    (Subgroup.mem_centralizer_singleton_iff.mp g.property)
  have hh := congrArg (symplecticCayleyGroup (I := I)) hc
  rw [map_mul, map_mul] at hh
  have hm := congrArg (fun x : Sp ↦ x.val) hh
  change (symplecticCompactConjugate g).val *
      (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val =
    (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val *
      (symplecticCompactConjugate g).val at hm
  rw [symplecticCayleyGroup_J, Matrix.mul_smul, Matrix.smul_mul] at hm
  have hcomm := smul_right_injective (M := N) Complex.I_ne_zero hm
  apply (symplecticBlockGrading_fixed_iff (symplecticCompactConjugate g).val).mp
  rw [← hcomm, Matrix.mul_assoc, blockGrading_square, Matrix.mul_one]

private theorem upperBlock_mul (X Y : N) (hX : X.toBlocks₁₂ = 0) :
    (X*Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, hX, Matrix.zero_mul, add_zero]

private theorem upperBlock_one : (1 : N).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

/-- Projection onto the upper-left block retains an actual inverse. -/
def symplecticCompactBlock : KC →* GL where
  toFun g :=
    { val := (symplecticCompactConjugate g).val.toBlocks₁₁
      inv := (symplecticCompactConjugate g⁻¹).val.toBlocks₁₁
      val_inv := by
        have h : symplecticCompactConjugate g * symplecticCompactConjugate g⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel, map_one]
        have hh := congrArg (fun x : Sp ↦ x.val.toBlocks₁₁) h
        change ((symplecticCompactConjugate g).val *
          (symplecticCompactConjugate g⁻¹).val).toBlocks₁₁ = (1 : N).toBlocks₁₁ at hh
        rw [upperBlock_one] at hh
        rw [upperBlock_mul _ _ (symplecticCompactConjugate_offDiagonal g).1] at hh
        exact hh
      inv_val := by
        have h : symplecticCompactConjugate g⁻¹ * symplecticCompactConjugate g = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        have hh := congrArg (fun x : Sp ↦ x.val.toBlocks₁₁) h
        change ((symplecticCompactConjugate g⁻¹).val *
          (symplecticCompactConjugate g).val).toBlocks₁₁ = (1 : N).toBlocks₁₁ at hh
        rw [upperBlock_one] at hh
        rw [upperBlock_mul _ _ (symplecticCompactConjugate_offDiagonal g⁻¹).1] at hh
        exact hh }
  map_one' := by
    apply Units.ext
    change (symplecticCompactConjugate (1 : KC)).val.toBlocks₁₁ = 1
    rw [map_one]
    exact upperBlock_one
  map_mul' g h := by
    apply Units.ext
    change (symplecticCompactConjugate (g*h)).val.toBlocks₁₁ =
      (symplecticCompactConjugate g).val.toBlocks₁₁ *
        (symplecticCompactConjugate h).val.toBlocks₁₁
    rw [map_mul]
    exact upperBlock_mul _ _ (symplecticCompactConjugate_offDiagonal g).1

theorem symplecticCompactConjugate_eq_Levi (g : KC) :
    symplecticCompactConjugate g = symplecticLeviGroup (symplecticCompactBlock g) := by
  let X := (symplecticCompactConjugate g).val
  let A := symplecticCompactBlock g
  obtain ⟨hB, hC⟩ := symplecticCompactConjugate_offDiagonal g
  have hm : Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ ∈ Sp := by
    have h := (symplecticCompactConjugate g).property
    change X ∈ Sp at h
    rw [← Matrix.fromBlocks_toBlocks X, hB, hC] at h
    exact h
  have hd : A.val.transpose * X.toBlocks₂₂ = 1 := by
    change X.toBlocks₁₁.transpose * X.toBlocks₂₂ = 1
    have h := (SymplecticGroup.fromBlocks_mem_iff.mp hm).2.2
    simpa only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero] using h
  have hD : X.toBlocks₂₂ = (A⁻¹).val.transpose := by
    calc
      _ = (A⁻¹).val.transpose * (A.val.transpose * X.toBlocks₂₂) := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one,
          Matrix.one_mul]
      _ = _ := by rw [hd, Matrix.mul_one]
  apply Subtype.ext
  change X = symplecticLeviGroupMatrix A
  rw [← Matrix.fromBlocks_toBlocks X, hB, hC, hD]
  rfl

theorem symplecticCompactBlock_injective :
    Function.Injective (symplecticCompactBlock (I := I)) := by
  intro g h he
  apply Subtype.ext
  apply symplecticCayleyGroup.injective
  change symplecticCompactConjugate g = symplecticCompactConjugate h
  rw [symplecticCompactConjugate_eq_Levi, symplecticCompactConjugate_eq_Levi, he]

theorem symplecticCompactBlock_surjective :
    Function.Surjective (symplecticCompactBlock (I := I)) := by
  intro A
  let g := symplecticCayleyGroup.symm (symplecticLeviGroup A)
  have hg : g ∈ KC := by
    rw [symplecticComplexCompact, Subgroup.mem_centralizer_singleton_iff]
    apply symplecticCayleyGroup.injective
    rw [map_mul, map_mul]
    have he : symplecticCayleyGroup g = symplecticLeviGroup A :=
      symplecticCayleyGroup.apply_symm_apply _
    rw [he]
    apply Subtype.ext
    change symplecticLeviGroupMatrix A *
      (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val =
      (symplecticCayleyGroup (SymplecticGroup.symJ I ℂ)).val * symplecticLeviGroupMatrix A
    rw [symplecticCayleyGroup_J]
    simp [symplecticLeviGroupMatrix, symplecticBlockGrading, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.fromBlocks_multiply]
  refine ⟨⟨g, hg⟩, ?_⟩
  apply Units.ext
  change (symplecticCayleyGroup (symplecticCayleyGroup.symm (symplecticLeviGroup A))).val.toBlocks₁₁ = A.val
  rw [symplecticCayleyGroup.apply_symm_apply]
  rfl

/-- The complex orthogonal symplectic group is the full general linear group
in the proved symplectic coordinates, including both inverse formulas. -/
def symplecticComplexCompactEquiv : KC ≃* GL :=
  MulEquiv.ofBijective symplecticCompactBlock
    ⟨symplecticCompactBlock_injective, symplecticCompactBlock_surjective⟩

theorem symplecticComplexCompactEquiv_conjugation (g : KC) :
    symplecticCayleyInverse I * g.val.val * symplecticCayleyMatrix I =
      symplecticLeviGroupMatrix (symplecticComplexCompactEquiv g) := by
  have h := congrArg Subtype.val (symplecticCompactConjugate_eq_Levi g)
  change (symplecticCayleyGroup (g : Sp)).val =
    symplecticLeviGroupMatrix (symplecticComplexCompactEquiv g) at h
  rw [symplecticCayleyGroup_apply] at h
  exact h

theorem symplecticComplexCompactEquiv_inverse (A : GL) :
    (symplecticComplexCompactEquiv.symm A).val.val =
      symplecticCayleyMatrix I * symplecticLeviGroupMatrix A * symplecticCayleyInverse I := by
  have h := symplecticComplexCompactEquiv_conjugation
    (symplecticComplexCompactEquiv.symm A)
  rw [symplecticComplexCompactEquiv.apply_symm_apply] at h
  have he := congrArg (fun Y : N ↦ symplecticCayleyMatrix I * Y * symplecticCayleyInverse I) h
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticCayleyMatrix I)
    (symplecticCayleyInverse I), symplecticCayley_mul_inverse, Matrix.one_mul,
    symplecticCayley_inverse_mul, Matrix.mul_one] using he

private theorem cayley_triple (A X B : N) :
    symplecticCayleyInverse I * (A * X * B) * symplecticCayleyMatrix I =
      (symplecticCayleyInverse I * A * symplecticCayleyMatrix I) *
        (symplecticCayleyInverse I * X * symplecticCayleyMatrix I) *
          (symplecticCayleyInverse I * B * symplecticCayleyMatrix I) := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticCayleyMatrix I)
    (symplecticCayleyInverse I), symplecticCayley_mul_inverse, Matrix.one_mul]

/-- The actual group conjugation in the original orthogonal symplectic
matrices becomes the full Levi conjugation under the proved coordinates. -/
theorem symplecticComplexCompact_adjoint (g : KC) (X : LieAlgebra.Symplectic.sp I ℂ) :
    symplecticCayleyInverse I * (g.val.val * X.val * (g⁻¹).val.val) *
      symplecticCayleyMatrix I =
      symplecticLeviGroupMatrix (symplecticComplexCompactEquiv g) *
        (symplecticCayley X).val *
          symplecticLeviGroupMatrix (symplecticComplexCompactEquiv g)⁻¹ := by
  rw [cayley_triple, symplecticComplexCompactEquiv_conjugation,
    symplecticComplexCompactEquiv_conjugation, map_inv, ← symplecticCayley_apply]

theorem symplecticComplexCompact_upper_action (g : KC) (B : symmetricMatrices I) :
    symplecticCayleyInverse I *
      (g.val.val * (symplecticCayley.symm (symplecticUpper B)).val * (g⁻¹).val.val) *
        symplecticCayleyMatrix I =
      (symplecticUpper (symmetricCongruence (symplecticComplexCompactEquiv g).val B)).val := by
  rw [symplecticComplexCompact_adjoint, symplecticCayley.apply_symm_apply]
  exact symplecticUpper_group_conjugation _ _

theorem symplecticComplexCompact_lower_action (g : KC) (B : symmetricMatrices I) :
    symplecticCayleyInverse I *
      (g.val.val * (symplecticCayley.symm (symplecticLower B)).val * (g⁻¹).val.val) *
        symplecticCayleyMatrix I =
      (symplecticLower (dualSymmetricCongruence (symplecticComplexCompactEquiv g) B)).val := by
  rw [symplecticComplexCompact_adjoint, symplecticCayley.apply_symm_apply]
  exact symplecticLower_group_conjugation _ _

end ClassicalFPP.SectionFour
