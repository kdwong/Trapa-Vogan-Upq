import ClassicalFPP.SectionFourSymplecticComplexification
import ClassicalFPP.ClassicalGroup

/-! The actual compact tangent coordinates and noncompact differentials
derived from the original Cartan involution. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open scoped TensorProduct

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  (P : CartanPair A₀ g₀)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "Coord" => ℂ ⊗[ℝ] A₀

private theorem original_complexTheta_fixed {X : 𝔤} (hX : X ∈ P.k) :
    complexificationLieEquiv P.theta X = X := by
  obtain ⟨z, rfl⟩ := hX
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change a ⊗ₜ[ℝ] P.theta x.val = a ⊗ₜ[ℝ] x.val
    rw [(mem_fixedLieSubalgebra P.theta _).mp x.property]
  | add z w hz hw => simpa only [map_add, hz, hw]

private theorem original_complexTheta_neg {X : 𝔤} (hX : X ∈ P.p) :
    complexificationLieEquiv P.theta X = -X := by
  change X ∈ P.pReal.baseChange ℂ at hX
  rw [Submodule.baseChange_eq_span] at hX
  refine Submodule.span_induction (p := fun z _ ↦ complexificationLieEquiv P.theta z = -z)
    ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨x, hx, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℝ] P.theta x = -((1 : ℂ) ⊗ₜ[ℝ] x)
    have h := Module.End.mem_eigenspace_iff.mp hx
    change P.theta x = (-1 : ℝ) • x at h
    rw [h, neg_one_smul, TensorProduct.tmul_neg]
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, neg_add]
  · intro a x _ hx
    rw [map_smul, hx, smul_neg]

theorem cartan_noncompact_iff_theta_neg (X : 𝔤) :
    X ∈ P.p ↔ complexificationLieEquiv P.theta X = -X := by
  constructor
  · exact original_complexTheta_neg P
  · intro h
    have hs : X ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
    rw [map_add, original_complexTheta_fixed P ha, original_complexTheta_neg P hb,
      neg_add] at h
    have he : a = -a := add_right_cancel h
    have hz : (2 : ℂ) • a = 0 := calc
      _ = a + a := two_smul _ _
      _ = -a + a := congrArg (· + a) he
      _ = 0 := neg_add_cancel _
    have ha₀ : a = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa only [ha₀, zero_add] using hb

theorem cartan_compact_iff_theta_fixed (X : 𝔤) :
    X ∈ P.k ↔ complexificationLieEquiv P.theta X = X := by
  constructor
  · exact original_complexTheta_fixed P
  · intro h
    have hs : X ∈ P.k.toSubmodule ⊔ P.p := by rw [P.isCompl_k_p.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs
    rw [map_add, original_complexTheta_fixed P ha, original_complexTheta_neg P hb] at h
    have he : -b = b := add_left_cancel h
    have hz : (2 : ℂ) • b = 0 := calc
      _ = b + b := two_smul _ _
      _ = -b + b := congrArg (· + b) he.symm
      _ = 0 := neg_add_cancel _
    have hb₀ : b = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    change a + b ∈ P.k.toSubmodule
    simpa only [hb₀, add_zero] using ha

variable {P} {I : Type*} [Fintype I] [LinearOrder I]

local notation "M" => Matrix I I ℂ
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp I ℂ

def symplecticCartanLieCoordinates (c : 𝔤 ≃ₗ⁅ℂ⁆ 𝔰𝔭) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔰𝔭 :=
  c.trans (symplecticCayley (I := I))

theorem symplecticCartanLieCoordinates_apply (c : 𝔤 ≃ₗ⁅ℂ⁆ 𝔰𝔭) (X : 𝔤) :
    symplecticCartanLieCoordinates c X = symplecticCayley (c X) := rfl

variable (c : (ℂ ⊗[ℝ] g₀) ≃ₗ⁅ℂ⁆ ↥(LieAlgebra.Symplectic.sp I ℂ))
variable (hθ : ∀ X : ℂ ⊗[ℝ] g₀,
  (c (complexificationLieEquiv P.theta X)).val = -(c X).val.transpose)

include c hθ

theorem symplecticCartanLieCoordinates_theta (X : 𝔤) :
    (symplecticCartanLieCoordinates c (complexificationLieEquiv P.theta X)).val =
      symplecticBlockGrading I * (symplecticCartanLieCoordinates c X).val *
        symplecticBlockGrading I := by
  rw [symplecticCartanLieCoordinates_apply, symplecticCartanLieCoordinates_apply]
  calc
    _ = symplecticCayleyInverse I * (c (complexificationLieEquiv P.theta X)).val *
      symplecticCayleyMatrix I := symplecticCayley_apply (c (complexificationLieEquiv P.theta X))
    _ = symplecticCayleyInverse I * (-(c X).val.transpose) * symplecticCayleyMatrix I :=
      congrArg (fun Y ↦ symplecticCayleyInverse I * Y * symplecticCayleyMatrix I) (hθ X)
    _ = _ := symplecticCayley_theta (c X)

theorem symplecticCartanLieCoordinates_noncompact (X : 𝔤) :
    X ∈ P.p ↔ symplecticCartanLieCoordinates c X ∈ symplecticNoncompactSpace I := by
  rw [cartan_noncompact_iff_theta_neg, symplecticCartanLieCoordinates,
    LieEquiv.trans_apply, ← symplecticCayley_noncompact_iff]
  constructor
  · intro h
    have he := congrArg (fun Y : 𝔤 ↦ (c Y).val) h
    rw [hθ, map_neg] at he
    exact neg_injective he
  · intro h
    apply c.injective
    apply Subtype.ext
    change (c (complexificationLieEquiv P.theta X)).val = (c (-X)).val
    rw [hθ, map_neg]
    exact congrArg Neg.neg h

omit c hθ in
theorem symplecticBlockGrading_fixed_iff (Y : Matrix (I ⊕ I) (I ⊕ I) ℂ) :
    symplecticBlockGrading I * Y * symplecticBlockGrading I = Y ↔
      Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 := by
  rw [← Matrix.fromBlocks_toBlocks Y]
  simp only [symplecticBlockGrading, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_neg, zero_add, add_zero,
    Matrix.fromBlocks_inj, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁]
  constructor
  · rintro ⟨_, hB, hC, _⟩
    constructor
    · have hz : (2 : ℂ) • Y.toBlocks₁₂ = 0 := calc
        _ = Y.toBlocks₁₂ + Y.toBlocks₁₂ := two_smul _ _
        _ = -Y.toBlocks₁₂ + Y.toBlocks₁₂ := congrArg (· + Y.toBlocks₁₂) hB.symm
        _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    · have hz : (2 : ℂ) • Y.toBlocks₂₁ = 0 := calc
        _ = Y.toBlocks₂₁ + Y.toBlocks₂₁ := two_smul _ _
        _ = -Y.toBlocks₂₁ + Y.toBlocks₂₁ := congrArg (· + Y.toBlocks₂₁) hC.symm
        _ = 0 := neg_add_cancel _
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro ⟨hB, hC⟩
    simp [hB, hC]

theorem symplecticCartanLieCoordinates_compact (X : 𝔤) :
    X ∈ P.k ↔
      (symplecticCartanLieCoordinates c X).val.toBlocks₁₂ = 0 ∧
        (symplecticCartanLieCoordinates c X).val.toBlocks₂₁ = 0 := by
  rw [cartan_compact_iff_theta_fixed, ← symplecticBlockGrading_fixed_iff]
  constructor
  · intro h
    calc
      _ = (symplecticCartanLieCoordinates c (complexificationLieEquiv P.theta X)).val :=
        (symplecticCartanLieCoordinates_theta c hθ X).symm
      _ = _ := congrArg (fun Y ↦ (symplecticCartanLieCoordinates c Y).val) h
  · intro h
    apply (symplecticCartanLieCoordinates c).injective
    apply Subtype.ext
    exact (symplecticCartanLieCoordinates_theta c hθ X).trans h

omit c hθ in
theorem symplectic_diagonal_blocks (X : 𝔰𝔭) :
    X.val.toBlocks₂₂ = -X.val.toBlocks₁₁.transpose := by
  have h := X.property
  change X.val ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ) at h
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
  change X.val.transpose * Matrix.J I ℂ = Matrix.J I ℂ * (-X.val) at h
  rw [← Matrix.fromBlocks_toBlocks X.val] at h
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, add_zero, zero_add] at h
  simpa only [Matrix.toBlocks_fromBlocks₁₂] using (congrArg Matrix.toBlocks₁₂ h).symm

omit c hθ in
theorem symplectic_compact_eq_Levi (X : 𝔰𝔭)
    (hX : X.val.toBlocks₁₂ = 0 ∧ X.val.toBlocks₂₁ = 0) :
    X = symplecticLevi X.val.toBlocks₁₁ := by
  apply Subtype.ext
  rw [← Matrix.fromBlocks_toBlocks X.val, hX.1, hX.2, symplectic_diagonal_blocks]
  rfl

def symplecticOriginalCompactMatrix : P.k →ₗ⁅ℂ⁆ M where
  toFun X := (symplecticCartanLieCoordinates c X.val).val.toBlocks₁₁
  map_add' X Y := by
    change (symplecticCartanLieCoordinates c (X.val + Y.val)).val.toBlocks₁₁ = _
    rw [map_add]
    rfl
  map_smul' a X := by
    change (symplecticCartanLieCoordinates c (a • X.val)).val.toBlocks₁₁ = _
    rw [map_smul]
    rfl
  map_lie' {X Y} := by
    change (symplecticCartanLieCoordinates c ⁅X.val, Y.val⁆).val.toBlocks₁₁ = _
    rw [(symplecticCartanLieCoordinates c).map_lie]
    have hx := symplectic_compact_eq_Levi (symplecticCartanLieCoordinates c X.val)
      ((symplecticCartanLieCoordinates_compact c hθ X.val).mp X.property)
    have hy := symplectic_compact_eq_Levi (symplecticCartanLieCoordinates c Y.val)
      ((symplecticCartanLieCoordinates_compact c hθ Y.val).mp Y.property)
    conv_lhs => rw [hx, hy, ← symplecticLevi.map_lie]
    rfl

theorem symplecticOriginalCompactMatrix_bijective :
    Function.Bijective (symplecticOriginalCompactMatrix c hθ) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    apply (symplecticCartanLieCoordinates c).injective
    calc
      _ = symplecticLevi ((symplecticOriginalCompactMatrix c hθ) X) :=
        symplectic_compact_eq_Levi _
          ((symplecticCartanLieCoordinates_compact c hθ X.val).mp X.property)
      _ = symplecticLevi ((symplecticOriginalCompactMatrix c hθ) Y) := congrArg symplecticLevi h
      _ = _ := (symplectic_compact_eq_Levi _
          ((symplecticCartanLieCoordinates_compact c hθ Y.val).mp Y.property)).symm
  · intro A
    let X := (symplecticCartanLieCoordinates c).symm (symplecticLevi A)
    have hx : X ∈ P.k := (symplecticCartanLieCoordinates_compact c hθ X).mpr (by
      dsimp only [X]
      rw [(symplecticCartanLieCoordinates c).apply_symm_apply]
      exact ⟨rfl, rfl⟩)
    refine ⟨⟨X, hx⟩, ?_⟩
    change (symplecticCartanLieCoordinates c X).val.toBlocks₁₁ = A
    dsimp only [X]
    rw [(symplecticCartanLieCoordinates c).apply_symm_apply]
    rfl

def symplecticOriginalCompactLieEquiv : P.k ≃ₗ⁅ℂ⁆ M :=
  LieEquiv.ofBijective (symplecticOriginalCompactMatrix c hθ)
    (symplecticOriginalCompactMatrix_bijective c hθ)

def symplecticAlgebraicCompactLieEquiv : AlgebraicGroupLieAlgebra ℂ Coord ≃ₗ⁅ℂ⁆ M :=
  ((LieEquiv.ofInjective P.inclusion P.injective_inclusion).trans
    (LieEquiv.ofEq _ P.k (congrArg SetLike.coe P.range_eq_fixed))).trans
      (symplecticOriginalCompactLieEquiv c hθ)

theorem symplecticAlgebraicCompactLieEquiv_inclusion
    (Z : AlgebraicGroupLieAlgebra ℂ Coord) :
    symplecticCartanLieCoordinates c (P.inclusion Z) =
      symplecticLevi (symplecticAlgebraicCompactLieEquiv c hθ Z) := by
  apply symplectic_compact_eq_Levi
  apply (symplecticCartanLieCoordinates_compact c hθ (P.inclusion Z)).mp
  change P.inclusion Z ∈ complexifiedLieSubalgebra (fixedLieSubalgebra P.theta)
  rw [← P.range_eq_fixed]
  exact P.inclusion.mem_range_self Z

theorem symplecticOriginalUpper_differential (Z : AlgebraicGroupLieAlgebra ℂ Coord)
    (B : symmetricMatrices I) :
    letI := P.adjoint
    symplecticCartanLieCoordinates c
      (coactComponent (tangentFunctional Coord Z)
        ((symplecticCartanLieCoordinates c).symm (symplecticUpper B))) =
      symplecticUpper (symmetricMatrixAction (symplecticAlgebraicCompactLieEquiv c hθ Z) B) := by
  letI := P.adjoint
  rw [P.adjoint_differential, (symplecticCartanLieCoordinates c).map_lie,
    (symplecticCartanLieCoordinates c).apply_symm_apply,
    symplecticAlgebraicCompactLieEquiv_inclusion c hθ, symplecticUpper_lie]

theorem symplecticOriginalLower_differential (Z : AlgebraicGroupLieAlgebra ℂ Coord)
    (B : symmetricMatrices I) :
    letI := P.adjoint
    symplecticCartanLieCoordinates c
      (coactComponent (tangentFunctional Coord Z)
        ((symplecticCartanLieCoordinates c).symm (symplecticLower B))) =
      symplecticLower (dualSymmetricMatrixAction (symplecticAlgebraicCompactLieEquiv c hθ Z) B) := by
  letI := P.adjoint
  rw [P.adjoint_differential, (symplecticCartanLieCoordinates c).map_lie,
    (symplecticCartanLieCoordinates c).apply_symm_apply,
    symplecticAlgebraicCompactLieEquiv_inclusion c hθ, symplecticLower_lie]

omit c hθ in
/-- For the concrete real symplectic Lie algebra the ambient coordinates
are constructed by scalar extension, rather than supplied as a hypothesis.
The Cartan involution is the original negative-transpose involution. -/
theorem exists_concreteSymplecticCartanCoordinates
    {J : Type*} [Fintype J] [LinearOrder J]
    [IsSemisimple ℝ (LieAlgebra.Symplectic.sp J ℝ)]
    (S : CartanPair A₀ (LieAlgebra.Symplectic.sp J ℝ))
    (hS : ∀ X, (S.theta X).val = -X.val.transpose) :
    ∃ (Φ : (ℂ ⊗[ℝ] ↥(LieAlgebra.Symplectic.sp J ℝ)) ≃ₗ⁅ℂ⁆
        ↥(LieAlgebra.Symplectic.sp J ℂ))
      (ξ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀) ≃ₗ⁅ℂ⁆ Matrix J J ℂ),
      (∀ X, X ∈ S.p ↔ Φ X ∈ symplecticNoncompactSpace J) ∧
      (∀ Z, Φ (S.inclusion Z) = symplecticLevi (ξ Z)) ∧
      (∀ Z B, letI := S.adjoint
        Φ (coactComponent (tangentFunctional (ℂ ⊗[ℝ] A₀) Z)
          (Φ.symm (symplecticUpper B))) =
          symplecticUpper (symmetricMatrixAction (ξ Z) B)) ∧
      (∀ Z B, letI := S.adjoint
        Φ (coactComponent (tangentFunctional (ℂ ⊗[ℝ] A₀) Z)
          (Φ.symm (symplecticLower B))) =
          symplecticLower (dualSymmetricMatrixAction (ξ Z) B)) := by
  let e := symplecticComplexification (I := J)
  have he : ∀ X, (e (complexificationLieEquiv S.theta X)).val = -(e X).val.transpose :=
    symplecticComplexification_theta S.theta hS
  refine ⟨symplecticCartanLieCoordinates e,
    symplecticAlgebraicCompactLieEquiv e he, ?_, ?_, ?_, ?_⟩
  · exact symplecticCartanLieCoordinates_noncompact e he
  · exact symplecticAlgebraicCompactLieEquiv_inclusion e he
  · exact symplecticOriginalUpper_differential e he
  · exact symplecticOriginalLower_differential e he

end ClassicalFPP.SectionFour
