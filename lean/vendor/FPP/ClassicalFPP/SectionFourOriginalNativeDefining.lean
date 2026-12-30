import ClassicalFPP.SectionFourOriginalContentGrading
import ClassicalFPP.SectionFourOriginalDeterminantUnitarity
import ClassicalFPP.SectionFourPairDeterminantCharacter
import ClassicalFPP.PairFiniteDual
import Mathlib.LinearAlgebra.Matrix.Dual

noncomputable section
open Matrix LieAlgebra WithConv HopfAlgebra
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem finite_dual_action_matrix {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (hA : AlgebraicPointsSeparate A) (T : Representations P) [FiniteDimensional ℂ T.V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ T.V) (Y : g) :
    LinearMap.toMatrix b.dualBasis b.dualBasis ((Representations.finiteDualModule hA T).action Y) =
      -(LinearMap.toMatrix b b (T.action Y)).transpose := by
  have he : (Representations.finiteDualModule hA T).action Y =
      -(Module.Dual.transpose (T.action Y)) := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    rfl
  rw [he, map_neg, LinearMap.toMatrix_transpose]

private theorem finite_dual_point_matrix {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (hA : AlgebraicPointsSeparate A) (T : Representations P) [FiniteDimensional ℂ T.V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ T.V)
    (k : WithConv (A →ₐ[ℂ] ℂ)) :
    LinearMap.toMatrix b.dualBasis b.dualBasis
      (atPoint k.ofConv (Representations.finiteDualModule hA T).coaction) =
        (LinearMap.toMatrix b b (atPoint (k⁻¹).ofConv T.coaction)).transpose := by
  have he : atPoint k.ofConv (Representations.finiteDualModule hA T).coaction =
      Module.Dual.transpose (atPoint (k⁻¹).ofConv T.coaction) := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    exact Representations.finiteDualModule_atPoint hA T k f v
  exact (congrArg (LinearMap.toMatrix b.dualBasis b.dualBasis) he).trans
    (by rw [LinearMap.toMatrix_transpose])

private theorem finite_dual_scalar_action {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (hA : AlgebraicPointsSeparate A) (T : Representations P) [FiniteDimensional ℂ T.V]
    (Y : g) (z : ℂ) (hY : T.action Y = (-z) • LinearMap.id) :
    (Representations.finiteDualModule hA T).action Y = z • LinearMap.id := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  let φ : Module.Dual ℂ T.V := f
  change -φ (T.action Y v) = z * φ v
  rw [hY]
  simp [LinearMap.smul_apply, map_smul, smul_eq_mul]

private theorem scalar_matrix {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V) {f : Module.End ℂ V}
    {M : Matrix ι ι ℂ} {z : ℂ} (h : LinearMap.toMatrix b b f = M)
    (hf : f = z • LinearMap.id) : M = z • 1 := by
  rw [← h, hf, map_smul, LinearMap.toMatrix_id]

private theorem finite_dual_determinant {A g : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (hA : AlgebraicPointsSeparate A) (T : Representations P) [FiniteDimensional ℂ T.V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ T.V)
    (k : WithConv (A →ₐ[ℂ] ℂ)) (m : ℕ) :
    letI : FiniteDimensional ℂ (Representations.finiteDualModule hA T).V :=
      inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))
    k.ofConv (pairDeterminantCoefficient (Representations.finiteDualModule hA T) ^ m) =
      (k⁻¹).ofConv (pairDeterminantCoefficient T ^ m) := by
  letI : FiniteDimensional ℂ (Representations.finiteDualModule hA T).V :=
    inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))
  have hp : k.ofConv (pairDeterminantCoefficient (Representations.finiteDualModule hA T)) =
      (atPoint k.ofConv (Representations.finiteDualModule hA T).coaction).det := by
    letI := (Representations.finiteDualModule hA T).coaction
    exact (det_atPoint k.ofConv (Representations.finiteDualModule hA T).coaction).symm
  have hq : (k⁻¹).ofConv (pairDeterminantCoefficient T) =
      (atPoint (k⁻¹).ofConv T.coaction).det := by
    letI := T.coaction
    exact (det_atPoint (k⁻¹).ofConv T.coaction).symm
  have h := congrArg Matrix.det (finite_dual_point_matrix hA T b k)
  rw [Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.det_toMatrix] at h
  rw [map_pow, map_pow]
  exact congrArg (fun z : ℂ ↦ z ^ m) (hp.trans (h.trans hq.symm))

variable (p q : ℕ) (a : ℝ) (ha : 0 < a)
local notation "c" => compactFactorSignedLevel p q a
local notation "B" => ℂ ⊗[ℝ] compactFactorCoordinateAlgebra p q a
local notation "hB" => compactFactorAlgebraicPointsSeparate p q a ha
local notation "E" => originalPositiveFactorDefiningModule p q a ha
local notation "L" => originalRotationLeviLie (p + q) c
local notation "b" => originalPositiveFactorDefiningBasis p q a ha
local notation "γ" => originalRotationLeviPairConjugation (p + q) c hB

/-- The defining module for the positive native grading is the
contragredient of the auxiliary positive-rotation eigenspace. -/
abbrev originalNativePositiveDefiningModule :=
  Representations.finiteDualModule hB E

local notation "F" => originalNativePositiveDefiningModule p q a ha

instance originalNativePositiveDefiningModule_finite : FiniteDimensional ℂ (F).V :=
  inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ (E).V))

def originalNativePositiveDefiningBasis : Module.Basis (Fin (p + q)) ℂ (F).V :=
  (b).dualBasis

def originalNativePositiveLieEquiv :=
  (originalPositiveFactorLieEquiv p q a ha).trans symplecticPhaseMatrixLieEquiv

theorem originalNativePositiveLieEquiv_apply (Y : L) :
    originalNativePositiveLieEquiv p q a ha Y =
      -(originalPositiveFactorLieEquiv p q a ha Y).transpose :=
  symplecticPhaseMatrixLieEquiv_apply _

theorem originalNativePositiveDefining_action_matrix (Y : L) :
    LinearMap.toMatrix (originalNativePositiveDefiningBasis p q a ha)
      (originalNativePositiveDefiningBasis p q a ha) ((F).action Y) =
        originalNativePositiveLieEquiv p q a ha Y := by
  change LinearMap.toMatrix (b).dualBasis (b).dualBasis ((F).action Y) = _
  exact (finite_dual_action_matrix hB E (b) Y).trans
    ((congrArg (fun M : Matrix (Fin (p + q)) (Fin (p + q)) ℂ ↦ -M.transpose)
      (originalPositiveFactorDefining_action_matrix p q a ha Y)).trans
        (originalNativePositiveLieEquiv_apply p q a ha Y).symm)

theorem originalNativePositiveDefining_compact_matrix (k : WithConv (B →ₐ[ℂ] ℂ)) :
    LinearMap.toMatrix (originalNativePositiveDefiningBasis p q a ha)
      (originalNativePositiveDefiningBasis p q a ha) (atPoint k.ofConv (F).coaction) =
        ((originalPositiveFactorCompactMatrix p q a ha).map (k⁻¹).ofConv).transpose := by
  change LinearMap.toMatrix (b).dualBasis (b).dualBasis (atPoint k.ofConv (F).coaction) = _
  exact (finite_dual_point_matrix hB E (b) k).trans
    (congrArg Matrix.transpose (originalPositiveFactorDefining_compact_matrix p q a ha (k⁻¹).ofConv))

def originalPositiveFactorNativeGrading : L :=
  ⟨originalNativeParameterElement (p + q) c,
    (originalNativeParameterElement_centralizer (p + q) c _).mp (by simp)⟩

theorem originalPositiveRotationDefining_grading :
    (E).action (originalPositiveFactorNativeGrading p q a) =
      (-(a : ℂ)) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  let v₀ : (Fin (p + q) ⊕ Fin (p + q)) → ℂ := v.val
  change (symplecticComplexification (originalNativeParameterElement (p + q) c)).val *ᵥ v₀ =
    (-(a : ℂ)) • v₀
  rw [originalNativeParameterElement_matrix, Matrix.smul_mulVec]
  change Complex.I • originalCompactRotation (p + q) c v₀ = _
  have he := (mem_originalRotationEigenspace (p + q) c hB ((a : ℂ) * Complex.I) v₀).mp v.property
  rw [he]
  have hs : Complex.I * ((a : ℂ) * Complex.I) = -(a : ℂ) := by
    calc
      _ = (Complex.I * Complex.I) * (a : ℂ) := by ring
      _ = _ := by rw [← pow_two, Complex.I_sq, neg_one_mul]
  exact (smul_smul Complex.I ((a : ℂ) * Complex.I) v₀).trans
    (congrArg (fun z : ℂ ↦ z • v₀) hs)

theorem originalNativePositiveDefining_grading :
    (F).action (originalPositiveFactorNativeGrading p q a) = (a : ℂ) • LinearMap.id := by
  exact finite_dual_scalar_action hB E _ (a : ℂ) (originalPositiveRotationDefining_grading p q a ha)

theorem originalNativePositiveLieEquiv_grading :
    originalNativePositiveLieEquiv p q a ha (originalPositiveFactorNativeGrading p q a) =
      (a : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) := by
  have h := originalNativePositiveDefining_action_matrix p q a ha
    (originalPositiveFactorNativeGrading p q a)
  exact scalar_matrix (originalNativePositiveDefiningBasis p q a ha) h
    (originalNativePositiveDefining_grading p q a ha)

def originalNativePositiveDeterminantCharacter (n : ℕ) :=
  pairDeterminantCharacter F (n + 1)

theorem originalNativePositiveDeterminant_differential (n : ℕ) (Y : L) :
    (originalNativePositiveDeterminantCharacter p q a ha n).differential Y =
      ((n + 1 : ℕ) : ℂ) * (originalNativePositiveLieEquiv p q a ha Y).trace := by
  change ((n + 1 : ℕ) : ℂ) * LinearMap.trace ℂ (F).V ((F).action Y) = _
  apply congrArg (fun z : ℂ ↦ ((n + 1 : ℕ) : ℂ) * z)
  exact (LinearMap.trace_eq_matrix_trace ℂ (originalNativePositiveDefiningBasis p q a ha)
    ((F).action Y)).trans (congrArg Matrix.trace (originalNativePositiveDefining_action_matrix p q a ha Y))

theorem originalNativePositiveDeterminant_differential_inverse (n : ℕ) (Y : L) :
    (originalNativePositiveDeterminantCharacter p q a ha n).differential Y =
      -(originalPositiveFactorDeterminantCharacter p q a ha n).differential Y := by
  rw [originalNativePositiveDeterminant_differential, originalNativePositiveLieEquiv_apply,
    Matrix.trace_neg, Matrix.trace_transpose, originalPositiveFactorDeterminant_differential, mul_neg]

theorem originalNativePositiveDeterminant_point_inverse (n : ℕ)
    (k : WithConv (B →ₐ[ℂ] ℂ)) :
    k.ofConv ((originalNativePositiveDeterminantCharacter p q a ha n).value : B) =
      (k⁻¹).ofConv ((originalPositiveFactorDeterminantCharacter p q a ha n).value : B) := by
  exact finite_dual_determinant hB E (b) k (n + 1)

/-- The full algebraic character, not just its infinitesimal character,
is inverted by the actual native defining representation. -/
theorem originalNativePositiveDeterminant_value_inverse (n : ℕ) :
    (originalNativePositiveDeterminantCharacter p q a ha n).value =
      (originalPositiveFactorDeterminantCharacter p q a ha n).value⁻¹ := by
  apply GroupLike.val_injective
  apply hB
  intro f
  rw [originalNativePositiveDeterminant_point_inverse p q a ha n (toConv f)]
  rfl

private theorem eval_group_like_inverse {C : Type*} [CommRing C] [HopfAlgebra ℂ C]
    (f : C →ₐ[ℂ] ℂ) (u : GroupLike ℂ C) :
    f (u⁻¹ : GroupLike ℂ C) = (f (u : C))⁻¹ := by
  have hm := congrArg (fun v : GroupLike ℂ C ↦ f (v : C)) (inv_mul_cancel u)
  change f ((u⁻¹ : GroupLike ℂ C) * (u : C)) = f 1 at hm
  rw [map_mul, map_one] at hm
  have hz : f (u : C) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hm
    exact zero_ne_one hm
  calc
    _ = f (u⁻¹ : GroupLike ℂ C) * (f (u : C) * (f (u : C))⁻¹) := by
      rw [mul_inv_cancel₀ hz, mul_one]
    _ = (f (u⁻¹ : GroupLike ℂ C) * f (u : C)) * (f (u : C))⁻¹ := by ring
    _ = _ := by rw [hm, one_mul]

theorem originalNativePositiveDeterminant_unitary (n : ℕ) :
    (originalNativePositiveDeterminantCharacter p q a ha n).IsUnitary γ := by
  have h := originalPositiveFactorDeterminant_unitary p q a ha n
  constructor
  · intro Y
    rw [originalNativePositiveDeterminant_differential_inverse,
      originalNativePositiveDeterminant_differential_inverse, h.1 Y, map_neg, neg_neg]
  · intro k
    have hv (f : B →ₐ[ℂ] ℂ) :
        f ((originalNativePositiveDeterminantCharacter p q a ha n).value : B) =
          (f ((originalPositiveFactorDeterminantCharacter p q a ha n).value : B))⁻¹ := by
      rw [originalNativePositiveDeterminant_value_inverse]
      exact eval_group_like_inverse f _
    rw [hv, hv, map_inv₀]
    have hi := congrArg Inv.inv (h.2 k)
    simpa only [_root_.mul_inv_rev, inv_one, mul_comm] using hi

end ClassicalFPP.SectionFour
