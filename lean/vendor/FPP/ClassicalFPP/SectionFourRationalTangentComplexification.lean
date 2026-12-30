import ClassicalFPP.SectionFourSymplecticDefiningRepresentation
import ClassicalFPP.ComplexPointFamily
import ClassicalFPP.RationalTangent

/-! Complexification of identity tangent derivations and differentiation
of the original rational defining representation along real points. -/

noncomputable section
open Langlands.LinearAlgebraicGroups TauCeti.Comodule Module WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {A₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
local notation "A" => ℂ ⊗[ℝ] A₀

local instance : Algebra A₀ ℝ := counitAlgebra ℝ A₀
local instance : Algebra A ℂ := counitAlgebra ℂ A

/-- Complex-linear extension of a real tangent functional at the identity. -/
def complexifiedIdentityFunctional (d : Derivation ℝ A₀ ℝ) : A →ₗ[ℂ] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.lsmul ℂ (A₀ →ₗ[ℝ] ℂ)).flip
      (Complex.ofRealCLM.toLinearMap.comp d.toLinearMap))

theorem complexifiedIdentityFunctional_tmul (d : Derivation ℝ A₀ ℝ)
    (z : ℂ) (a : A₀) :
    complexifiedIdentityFunctional d (z ⊗ₜ[ℝ] a) = z * (d a : ℂ) := by
  simp [complexifiedIdentityFunctional, smul_eq_mul]

private theorem complexifiedIdentityFunctional_mul (d : Derivation ℝ A₀ ℝ) (x y : A) :
    complexifiedIdentityFunctional d (x * y) =
      Coalgebra.counit (R := ℂ) x * complexifiedIdentityFunctional d y +
        Coalgebra.counit (R := ℂ) y * complexifiedIdentityFunctional d x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz =>
    simp only [add_mul, map_add, hx, hz]
    ring
  | tmul z a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y w hy hw =>
      simp only [mul_add, map_add, hy, hw]
      ring
    | tmul w b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,
        complexifiedIdentityFunctional_tmul, complexifiedIdentityFunctional_tmul,
        complexifiedIdentityFunctional_tmul]
      have hd : d (a * b) =
          Coalgebra.counit (R := ℝ) a * d b + Coalgebra.counit (R := ℝ) b * d a :=
        d.leibniz a b
      rw [hd]
      change z * w * ((Coalgebra.counit (R := ℝ) a * d b +
          Coalgebra.counit (R := ℝ) b * d a : ℝ) : ℂ) =
        ((Coalgebra.counit (R := ℝ) a : ℂ) * z) * (w * (d b : ℂ)) +
          ((Coalgebra.counit (R := ℝ) b : ℂ) * w) * (z * (d a : ℂ))
      push_cast
      ring

/-- The extended functional is the tangent derivation of the complexified
coordinate algebra at its original identity. -/
def complexifiedIdentityDerivation (d : Derivation ℝ A₀ ℝ) : Derivation ℂ A ℂ :=
  Derivation.mk' (complexifiedIdentityFunctional d) (by
    intro x y
    change complexifiedIdentityFunctional d (x * y) =
      Coalgebra.counit (R := ℂ) x * complexifiedIdentityFunctional d y +
        Coalgebra.counit (R := ℂ) y * complexifiedIdentityFunctional d x
    exact complexifiedIdentityFunctional_mul d x y)

theorem complexifiedIdentityDerivation_tmul (d : Derivation ℝ A₀ ℝ)
    (z : ℂ) (a : A₀) :
    complexifiedIdentityDerivation d (z ⊗ₜ[ℝ] a) = z * (d a : ℂ) :=
  complexifiedIdentityFunctional_tmul d z a

/-- Left translation extends the complexified identity tangent to the
original algebraic group Lie algebra. -/
def complexifiedIdentityTangent (d : Derivation ℝ A₀ ℝ) : AlgebraicGroupLieAlgebra ℂ A :=
  identityDerivationEquivLeftInvariant ℂ A (complexifiedIdentityDerivation d)

theorem tangentFunctional_complexifiedIdentityTangent (d : Derivation ℝ A₀ ℝ) :
    tangentFunctional A (complexifiedIdentityTangent d) = complexifiedIdentityFunctional d := by
  have h := (identityDerivationEquivLeftInvariant ℂ A).symm_apply_apply
    (complexifiedIdentityDerivation d)
  exact congrArg (fun D : Derivation ℂ A ℂ ↦ D.toLinearMap) h

/-- A real curve whose regular functions differentiate to d has the
complexified identity tangent on every complex regular function. -/
theorem hasDerivAt_complexPoint_of_realTangent (d : Derivation ℝ A₀ ℝ)
    (η : ℝ → A₀ →ₐ[ℝ] ℝ)
    (hη : ∀ a, HasDerivAt (fun t ↦ η t a) (d a) 0) (x : A) :
    HasDerivAt (fun t ↦ complexPoint A₀ (η t) x)
      (tangentFunctional A (complexifiedIdentityTangent d) x) 0 := by
  rw [tangentFunctional_complexifiedIdentityTangent]
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  | add x y hx hy =>
    convert hx.add hy using 1 <;>
      solve
      | rfl
      | simp only [map_add]
      | funext t; simp only [map_add, Pi.add_apply]
  | tmul z a =>
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hη a)).const_mul z
    convert h using 1 <;>
      first | rfl | simp only [complexPoint_tmul, complexifiedIdentityFunctional_tmul,
        Function.comp_apply, Complex.ofRealCLM_apply]

variable {J : Type*} [Fintype J] [DecidableEq J]

def rationalDefiningDifferentialMatrix (E : RationalRepresentation A₀ (J → ℂ))
    (Z : AlgebraicGroupLieAlgebra ℂ A) : Matrix J J ℂ :=
  fun i j ↦ tangentFunctional A Z (rationalDefiningCoefficientMatrix E i j)

/-- The derivative coefficient matrix is the matrix of the original
comodule tangent action, in the standard basis. -/
theorem rationalDefiningDifferentialMatrix_eq (E : RationalRepresentation A₀ (J → ℂ))
    (Z : AlgebraicGroupLieAlgebra ℂ A) :
    rationalDefiningDifferentialMatrix E Z =
      (letI := E; LinearMap.toMatrix' (coactComponent (tangentFunctional A Z))) := by
  letI := E
  let b := Pi.basisFun ℂ J
  symm
  rw [← LinearMap.toMatrix_eq_toMatrix']
  ext i j
  rw [LinearMap.toMatrix_apply]
  change b.repr (coactComponent (tangentFunctional A Z) (b j)) i =
    tangentFunctional A Z ((coefficientMatrix (C := A) b) i j)
  rw [coefficientMatrix_apply, matrixCoefficient_def]
  change b.repr (LinearMap.tensorComponent (tangentFunctional A Z) (E.coact (b j))) i =
    tangentFunctional A Z (TensorProduct.lid ℂ A
      (TensorProduct.map (b.coord i) LinearMap.id (E.coact (b j))))
  generalize E.coact (b j) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, Finsupp.add_apply, ht, hu]
  | tmul v a => simp [Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- Differentiation of the actual rational defining matrices along a
real curve is exactly the original algebraic tangent action. -/
theorem rationalDefiningPointMatrix_hasDerivAt
    (E : RationalRepresentation A₀ (J → ℂ)) (d : Derivation ℝ A₀ ℝ)
    (η : ℝ → A₀ →ₐ[ℝ] ℝ)
    (hη : ∀ a, HasDerivAt (fun t ↦ η t a) (d a) 0) (i j : J) :
    HasDerivAt (fun t ↦ rationalDefiningPointMatrix E
      (toConv (complexPoint A₀ (η t))) i j)
      (rationalDefiningDifferentialMatrix E (complexifiedIdentityTangent d) i j) 0 := by
  have h := hasDerivAt_complexPoint_of_realTangent d η hη
    (rationalDefiningCoefficientMatrix E i j)
  simpa only [rationalDefiningPointMatrix_eq, Matrix.map_apply, ofConv_toConv,
    rationalDefiningDifferentialMatrix] using h

end ClassicalFPP.SectionFour
