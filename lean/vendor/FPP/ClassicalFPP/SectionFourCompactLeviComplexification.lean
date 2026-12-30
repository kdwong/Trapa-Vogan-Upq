import ClassicalFPP.SectionFourCompactLeviCentralizer
import ClassicalFPP.SectionFourCompactHopfEquivalence

noncomputable section
open Matrix
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ)
local notation "K" => compactSymplecticCoordinateAlgebra r
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "A" => ℂ ⊗[ℝ] K
local notation "B" => ℂ ⊗[ℝ] L
local notation "Idx" => Fin r ⊕ Fin r

/-- The complexification of the original real compact Levi restriction. -/
def compactLeviComplexRestriction : A →ₐc[ℂ] B :=
  Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (compactLeviRestriction r c).hom

theorem compactLeviComplexRestriction_tmul (z : ℂ) (x : K) :
    compactLeviComplexRestriction r c (z ⊗ₜ[ℝ] x) =
      z ⊗ₜ[ℝ] (compactLeviRestriction r c).hom x := rfl

theorem compactLeviComplexRestriction_surjective :
    Function.Surjective (compactLeviComplexRestriction r c) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul z x =>
    obtain ⟨y, rfl⟩ := compactLeviRestriction_surjective r c x
    exact ⟨z ⊗ₜ[ℝ] y, rfl⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

def compactLeviComplexDefiningMatrix : Matrix Idx Idx B :=
  (compactLeviGenericMatrix r c).map (Algebra.TensorProduct.includeRight : L →ₐ[ℝ] B)

theorem compactLeviComplexDefiningMatrix_restriction :
    compactLeviComplexDefiningMatrix r c =
      (compactComplexDefiningMatrix r).map (compactLeviComplexRestriction r c).toAlgHom := by
  have h := compactLeviGenericMatrix_restriction r c
  ext i j
  have hij := congrArg (fun M : Matrix Idx Idx L ↦ M i j) h
  change (1 : ℂ) ⊗ₜ[ℝ] compactLeviGenericMatrix r c i j =
    (1 : ℂ) ⊗ₜ[ℝ] (compactLeviRestriction r c).hom (compactSymplecticGenericMatrix r i j)
  exact congrArg (fun x : L ↦ (1 : ℂ) ⊗ₜ[ℝ] x) hij

/-- The actual invertible defining block, obtained by restriction of the
original universal compact matrix. -/
def compactLeviUniversalGeneralLinear : Matrix.GeneralLinearGroup (Fin r) B :=
  Matrix.GeneralLinearGroup.map (compactLeviComplexRestriction r c).toAlgHom.toRingHom
    (compactUniversalGeneralLinear r)

theorem compactLeviUniversalGeneralLinear_matrix :
    (compactLeviUniversalGeneralLinear r c).val =
      (scalarSymplecticCayley (compactLeviComplexDefiningMatrix r c)).toBlocks₁₁ := by
  rw [compactLeviComplexDefiningMatrix_restriction, ← scalarSymplecticCayley_map]
  rfl

/-- The original general-linear compact coordinate isomorphism followed by
the original Levi restriction; this is a surjective bialgebra morphism. -/
def compactLeviGeneralLinearRestriction :
    TauCeti.GeneralLinear.coordinateHopfAlgebra ℂ r →ₐc[ℂ] B :=
  (compactLeviComplexRestriction r c).comp (compactGeneralLinearHopfEquiv r).toBialgHom

theorem compactLeviGeneralLinearRestriction_surjective :
    Function.Surjective (compactLeviGeneralLinearRestriction r c) :=
  (compactLeviComplexRestriction_surjective r c).comp (compactGeneralLinearHopfEquiv r).surjective

theorem compactLeviGeneralLinearRestriction_matrix :
    (TauCeti.GeneralLinear.genericMatrix ℂ r).map
      (compactLeviGeneralLinearRestriction r c).toAlgHom =
        (compactLeviUniversalGeneralLinear r c).val := by
  change ((TauCeti.GeneralLinear.genericMatrix ℂ r).map
    (compactGeneralLinearCoordinateHom r)).map (compactLeviComplexRestriction r c).toAlgHom = _
  rw [compactGeneralLinearCoordinateHom_matrix]
  rfl

end ClassicalFPP.SectionFour
