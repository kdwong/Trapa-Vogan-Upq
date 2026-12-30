import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryGeneratorAction
import AlgebraicFPP.PieriSignedMatrix
import AlgebraicFPP.UnitarySplitCompact

/-! Adjoints of real polynomials in the ambient generators for the unitary real form. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open SpectralPolynomial.MatrixUnit UnitaryBlockDatum Finset Polynomial
variable (C)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι₀" => UniversalEnvelopingAlgebra.ι ℂ (L := g)
local notation "δ" => axisShift p q

open UnitaryPieri
variable {X : Representations.{0} P} (H : X.InvariantHermitianForm F.conjugation)

/-- The diagonal signs of the signature matrix in the original basis. -/
def rowSign (p q : ℕ) (i : Fin (p+q)) : ℂ := if row p q i then -1 else 1

theorem rowSign_square (i : I) : rowSign p q i * rowSign p q i = 1 := by
  unfold rowSign
  split <;> norm_num

theorem conjugate_generator (i j : I) :
    F.conjugation.lie (C.generatorUnit i j) =
      -(rowSign p q i * rowSign p q j) • C.generatorUnit j i := by
  apply C.lie.injective
  change C.lie (F.conjugation.lie (C.generatorUnit i j)) =
    C.lie (-(rowSign p q i * rowSign p q j) • C.generatorUnit j i)
  rw [C.lieConjugation,map_smul,lie_generatorUnit,lie_generatorUnit,signature_diagonal]
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul,
    Matrix.conjTranspose_apply]
  by_cases he : i = b ∧ j = a
  · obtain ⟨rfl,rfl⟩ := he
    simp [rowSign,mul_comm]
  have he' : ¬ (j = a ∧ i = b) := fun h ↦ he h.symm
  simp [Matrix.single_apply,he,he']

theorem generator_adjoint (i j : I) (x y : X.V) :
    H.toForm (X.action (C.generatorUnit i j) x) y =
      (rowSign p q i * rowSign p q j) * H.toForm x (X.action (C.generatorUnit j i) y) := by
  rw [H.lieInvariant,C.conjugate_generator,map_smul,LinearMap.smul_apply,neg_smul,
    neg_neg,map_smul,smul_eq_mul]

theorem generator_adjoint_compact (i j : I) (he : row p q i = row p q j) (x y : X.V) :
    H.toForm (X.action (C.generatorUnit i j) x) y =
      H.toForm x (X.action (C.generatorUnit j i) y) := by
  have hh : rowSign p q i = rowSign p q j := by rw [rowSign,rowSign,he]
  rw [C.generator_adjoint H,hh,rowSign_square,one_mul]

theorem polynomial_adjoint (P' : ℝ[X]) (i j : I) (h : row p q i ≠ row p q j)
    (x y : X.V) :
    H.toForm (UniversalEnvelopingAlgebra.lift ℂ X.action (C.polynomialUnits P' i j) x) y =
      -H.toForm x (UniversalEnvelopingAlgebra.lift ℂ X.action (C.polynomialUnits P' j i) y) := by
  letI := Module.compHom X.V (algebraMap ℝ ℂ)
  letI : IsScalarTower ℝ ℂ X.V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : SMulCommClass ℂ ℝ X.V :=
    ⟨fun z c y ↦ smul_comm z ((algebraMap ℝ ℂ) c) y⟩
  have hs : SignedMatrix H.toForm (rowSign p q) (C.generatorMatrix X.action) :=
    C.generator_adjoint H
  have ha : SignedMatrix H.toForm (rowSign p q) (C.normalizedMatrix X.action) :=
    hs.add (SignedMatrix.scalar rowSign_square _)
  have he : rowSign p q i * rowSign p q j = -1 := by
    unfold rowSign
    cases hi : row p q i <;> cases hj : row p q j <;> simp [hi,hj] at h ⊢
  rw [C.polynomialUnits_action,C.polynomialUnits_action,ha.polynomial rowSign_square,he,
    neg_one_mul]

end UnitaryMatrixCoordinates

end ClassicalFPP
