import SharedGK.Modules.Basic
import ClassicalFPP.RationalFiniteDual
import Mathlib.RingTheory.Bialgebra.TensorProduct

noncomputable section

open scoped ComplexConjugate TensorProduct
open WithConv

namespace ClassicalFPP

/-- The conjugation of a complex coordinate Hopf algebra defined over the reals. -/
structure CoordinateConjugation (B : Type*) [CommRing B] [HopfAlgebra ℂ B] where
  equiv : B ≃ₛₗ[starRingEnd ℂ] B
  involutive : Function.Involutive equiv
  map_one : equiv 1 = 1
  map_mul : ∀ a b, equiv (a * b) = equiv a * equiv b
  counit : ∀ b, Coalgebra.counit (R := ℂ) (equiv b) = conj (Coalgebra.counit (R := ℂ) b)
  comul : ∀ b, Coalgebra.comul (R := ℂ) (equiv b) =
    TensorProduct.congr equiv equiv (Coalgebra.comul (R := ℂ) b)

namespace CoordinateConjugation

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] (γ : CoordinateConjugation B)

local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)

/-- Conjugation of a complex point of an affine group defined over the reals. -/
def point (p : Points) : Points := toConv
  { toFun := fun b ↦ conj (p.ofConv (γ.equiv b))
    map_zero' := by simp
    map_one' := by simp [γ.map_one]
    map_add' := by simp
    map_mul' := by simp [γ.map_mul]
    commutes' := fun z ↦ by
      rw [show (algebraMap ℂ B) z = z • (1 : B) by simp [Algebra.smul_def],
        γ.equiv.map_smulₛₗ, γ.map_one, map_smul, _root_.map_one p.ofConv]
      simp [smul_eq_mul] }

@[simp] theorem point_apply (p : Points) (b : B) :
    (γ.point p).ofConv b = conj (p.ofConv (γ.equiv b)) := rfl

theorem point_involutive : Function.Involutive γ.point := by
  intro p
  apply WithConv.ofConv_injective
  ext b
  simp only [point_apply, Complex.conj_conj]
  rw [γ.involutive b]

@[simp] theorem point_one : γ.point 1 = 1 := by
  apply WithConv.ofConv_injective
  ext b
  change conj ((1 : Points) (γ.equiv b)) = (1 : Points) b
  simp only [AlgHom.convOne_apply, Algebra.algebraMap_self_apply,
    γ.counit, Complex.conj_conj]

@[simp] theorem point_mul (p q : Points) : γ.point (p * q) = γ.point p * γ.point q := by
  apply WithConv.ofConv_injective
  ext b
  change conj ((p * q) (γ.equiv b)) = (γ.point p * γ.point q) b
  rw [AlgHom.convMul_apply, AlgHom.convMul_apply, γ.comul]
  generalize Coalgebra.comul (R := ℂ) b = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul x y => simp [TensorProduct.congr_tmul, Algebra.TensorProduct.lift_tmul, point_apply]

/-- The real-form involution on the group of algebraic points. -/
def pointEquiv : Points ≃* Points where
  toFun := γ.point
  invFun := γ.point
  left_inv := γ.point_involutive
  right_inv := γ.point_involutive
  map_mul' := γ.point_mul

@[simp] theorem point_inv (p : Points) : γ.point p⁻¹ = (γ.point p)⁻¹ :=
  γ.pointEquiv.map_inv p

/-- The algebraic points fixed by the real-form involution form a subgroup. -/
def fixedPointSubgroup : Subgroup Points where
  carrier := {p | γ.point p = p}
  one_mem' := γ.point_one
  mul_mem' := by
    intro p q hp hq
    change γ.point p = p at hp
    change γ.point q = q at hq
    change γ.point (p * q) = p * q
    rw [γ.point_mul, hp, hq]
  inv_mem' := by
    intro p hp
    change γ.point p = p at hp
    change γ.point p⁻¹ = p⁻¹
    rw [γ.point_inv, hp]

@[simp] theorem fixedPointSubgroup_condition (p : γ.fixedPointSubgroup) :
    γ.point (p : Points) = p := p.property

/-- A coordinate functional conjugated by the real form. -/
def functional (f : B →ₗ[ℂ] ℂ) : B →ₗ[ℂ] ℂ where
  toFun b := conj (f (γ.equiv b))
  map_add' _ _ := by simp
  map_smul' a b := by simp [map_smulₛₗ]

@[simp] theorem functional_apply (f : B →ₗ[ℂ] ℂ) (b : B) :
    γ.functional f b = conj (f (γ.equiv b)) := rfl

@[simp] theorem functional_point (p : Points) :
    γ.functional p.ofConv.toLinearMap = (γ.point p).ofConv.toLinearMap := rfl

end CoordinateConjugation
end ClassicalFPP

