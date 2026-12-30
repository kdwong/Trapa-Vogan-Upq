import ClassicalFPP.SectionFiveQuaternionicCompactEquivalence
import ClassicalFPP.SectionFourCompactAdjointDifferential
import ClassicalFPP.SectionFourTangentDualNumbers
import Mathlib.LinearAlgebra.Matrix.DualNumber

/-! The actual rational defining differential of the compact quaternionic factor. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Matrix LieAlgebra Langlands.ClassicalAndExceptionalGroups
open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

private theorem dualNumber_symplectic_snd (r : ℕ)
    (X : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (DualNumber ℂ))
    (hX : X ∈ Matrix.symplecticGroup (Fin r) (DualNumber ℂ))
    (h₀ : X.map TrivSqZeroExt.fst = 1) :
    X.map TrivSqZeroExt.snd ∈ LieAlgebra.Symplectic.sp (Fin r) ℂ := by
  let T := Matrix.dualNumberEquiv (R := ℂ) (n := Fin r ⊕ Fin r)
  have ht : T X.transpose = ((T X).fst.transpose, (T X).snd.transpose) := rfl
  have hj : T (Matrix.J (Fin r) (DualNumber ℂ)) = (Matrix.J (Fin r) ℂ, 0) := by
    apply TrivSqZeroExt.ext
    · exact Matrix.map_J (Fin r) (TrivSqZeroExt.fstHom ℂ ℂ ℂ)
    · change (Matrix.J (Fin r) (DualNumber ℂ)).map TrivSqZeroExt.snd = 0
      ext (i | i) (j | j) <;> by_cases hij : i = j <;>
        simp [Matrix.J, Matrix.fromBlocks, hij]
  have hf : (T X).fst = 1 := h₀
  have h := congrArg T (SymplecticGroup.mem_iff'.mp hX)
  rw [map_mul, map_mul, ht, hj] at h
  have hs := congrArg TrivSqZeroExt.snd h
  change ((T X).fst.transpose * Matrix.J (Fin r) ℂ) * (T X).snd +
    ((T X).fst.transpose * 0 + (T X).snd.transpose * Matrix.J (Fin r) ℂ) * (T X).fst = 0 at hs
  simp only [hf, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, zero_add] at hs
  change X.map TrivSqZeroExt.snd ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin r) ℂ)
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (T X).snd.transpose * Matrix.J (Fin r) ℂ = Matrix.J (Fin r) ℂ * (-(T X).snd)
  rw [Matrix.mul_neg, eq_neg_iff_add_eq_zero]
  exact (add_comm _ _).trans hs

variable (r : ℕ)
local notation "n" => r + r
local notation "K" => quaternionicCompactCoordinateAlgebra r
local notation "B" => ℂ ⊗[ℝ] K
local notation "Idx" => Fin r ⊕ Fin r
local notation "E" => toSymplecticBlocks r ℂ
local notation "spC" => LieAlgebra.Symplectic.sp (Fin r) ℂ

theorem quaternionicCompactUpperCoordinate_ext {S : Type*} [CommRing S] [Algebra ℂ S]
    {f g : B →ₐ[ℂ] S}
    (h : (quaternionicCompactUniversal r).val.map f = (quaternionicCompactUniversal r).val.map g) : f = g := by
  have he : f.comp (quaternionicCompactSymplecticRestriction r).toAlgHom =
      g.comp (quaternionicCompactSymplecticRestriction r).toAlgHom := by
    have hm : (bilinearStabilizerGenericMatrix (symplecticFormMatrix ℂ r)).map
        (f.comp (quaternionicCompactSymplecticRestriction r).toAlgHom) =
      (bilinearStabilizerGenericMatrix (symplecticFormMatrix ℂ r)).map
        (g.comp (quaternionicCompactSymplecticRestriction r).toAlgHom) := by
      rw [AlgHom.coe_comp, AlgHom.coe_comp, ← Matrix.map_map, ← Matrix.map_map,
        quaternionicCompactSymplecticRestriction_matrix]
      exact h
    apply Ideal.Quotient.algHom_ext ℂ
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    rw [← TauCeti.GeneralLinear.genericMatrix_apply]
    exact congrArg (fun M : Matrix (Fin n) (Fin n) S ↦ M i j) hm
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := (quaternionicCompactSymplecticHopfEquiv r).surjective x
  exact AlgHom.congr_fun he y

def quaternionicCompactDefiningMatrixLieHom : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ Matrix Idx Idx ℂ :=
  letI := quaternionicCompactDefiningRepresentation r
  (E).toLieEquiv.toLieHom.comp
    ((LinearMap.toMatrixAlgEquiv' : Module.End ℂ (Fin n → ℂ) ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ).toLieEquiv.toLieHom.comp
      (lieAction (Fin n → ℂ)))

theorem quaternionicCompactDefiningMatrixLieHom_apply (Z : AlgebraicGroupLieAlgebra ℂ B) :
    quaternionicCompactDefiningMatrixLieHom r Z =
      E ((quaternionicCompactUniversal r).val.map (tangentFunctional B Z)) := by
  let := quaternionicCompactDefiningRepresentation r
  change E (LinearMap.toMatrix' (coactComponent (tangentFunctional B Z))) = _
  rw [← rationalDefiningDifferentialMatrix_eq (quaternionicCompactDefiningRepresentation r) Z]
  change E ((rationalDefiningCoefficientMatrix (quaternionicCompactDefiningRepresentation r)).map
    (tangentFunctional B Z)) = _
  rw [quaternionicCompactDefiningRepresentation_coefficients]

theorem quaternionicCompactDefiningMatrixLieHom_mem (Z : AlgebraicGroupLieAlgebra ℂ B) :
    quaternionicCompactDefiningMatrixLieHom r Z ∈ spC := by
  let P := toSymplecticBlocks r (DualNumber ℂ)
    ((quaternionicCompactUniversal r).val.map (tangentDualNumberPoint Z))
  have hp : P ∈ Matrix.symplecticGroup (Fin r) (DualNumber ℂ) := by
    have h := SymplecticGroup.map_mem (quaternionicCompactUniversal_symplectic r) (tangentDualNumberPoint Z)
    rwa [toSymplecticBlocks_map] at h
  have hc := rationalDefiningCoefficientMatrix_counit (quaternionicCompactDefiningRepresentation r)
  rw [quaternionicCompactDefiningRepresentation_coefficients] at hc
  have hf : ((quaternionicCompactUniversal r).val.map (tangentDualNumberPoint Z)).map TrivSqZeroExt.fst = 1 := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hc
  have h₀ : P.map TrivSqZeroExt.fst = 1 := by
    rw [toSymplecticBlocks_map, hf, map_one]
  have h := dualNumber_symplectic_snd r P hp h₀
  rw [quaternionicCompactDefiningMatrixLieHom_apply]
  exact h

def quaternionicCompactDefiningSymplecticLieHom : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ spC where
  toFun Z := ⟨quaternionicCompactDefiningMatrixLieHom r Z, quaternionicCompactDefiningMatrixLieHom_mem r Z⟩
  map_add' Z W := Subtype.ext (map_add (quaternionicCompactDefiningMatrixLieHom r) Z W)
  map_smul' z Z := Subtype.ext (map_smul (quaternionicCompactDefiningMatrixLieHom r) z Z)
  map_lie' {Z W} := Subtype.ext (LieHom.map_lie (quaternionicCompactDefiningMatrixLieHom r) Z W)

theorem quaternionicCompactDefiningSymplecticLieHom_injective :
    Function.Injective (quaternionicCompactDefiningSymplecticLieHom r) := by
  intro Z W h
  have hm := congrArg Subtype.val h
  change quaternionicCompactDefiningMatrixLieHom r Z = quaternionicCompactDefiningMatrixLieHom r W at hm
  rw [quaternionicCompactDefiningMatrixLieHom_apply, quaternionicCompactDefiningMatrixLieHom_apply] at hm
  have hp : tangentDualNumberPoint Z = tangentDualNumberPoint W := by
    apply quaternionicCompactUpperCoordinate_ext r
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · rfl
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) ((E).injective hm)
  apply algebraicTangent_ext
  intro b
  exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hp b)

end ClassicalFPP.SectionFive
