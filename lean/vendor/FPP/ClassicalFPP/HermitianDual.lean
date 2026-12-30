import ClassicalFPP.AlgebraicCohomology
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The algebraic space of conjugate-linear functionals. -/
abbrev FullHermitianDual (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ⋆[ℂ] ℂ

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

private def hermitianDualEnd (A : Module.End ℂ V) : Module.End ℂ (FullHermitianDual V) where
  toFun f := -f.comp A
  map_add' f h := by ext v; simp [add_comm]
  map_smul' c f := by ext v; simp

@[simp] private theorem hermitianDualEnd_apply (A : Module.End ℂ V) (f : FullHermitianDual V) (v : V) :
    hermitianDualEnd A f v = -f (A v) := rfl

variable (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (κ : g →ₗ⋆[ℂ] g)
  (hκ : ∀ x y, κ ⁅x, y⁆ = ⁅κ x, κ y⁆)

/-- The real-form contragredient Lie action on conjugate-linear functionals. -/
def fullHermitianDualAction : g →ₗ⁅ℂ⁆ Module.End ℂ (FullHermitianDual V) where
  toFun x := hermitianDualEnd (σ (κ x))
  map_add' x y := by
    ext f v
    simp [hermitianDualEnd_apply, map_add, LinearMap.add_apply, add_comm]
  map_smul' a x := by
    ext f v
    change -f (σ (κ (a • x)) v) = a • (-f (σ (κ x) v))
    rw [map_smulₛₗ, map_smul, LinearMap.smul_apply, map_smulₛₗ]
    simp
  map_lie' := by
    intro x y
    ext f v
    change -f (σ (κ ⁅x, y⁆) v) =
      ⁅hermitianDualEnd (σ (κ x)), hermitianDualEnd (σ (κ y))⁆ f v
    rw [hκ, LieHom.map_lie]
    simp [Ring.lie_def, Module.End.mul_apply, LinearMap.sub_apply, hermitianDualEnd_apply, neg_sub]

@[simp] theorem fullHermitianDualAction_apply (x : g) (f : FullHermitianDual V) (v : V) :
    fullHermitianDualAction σ κ hκ x f v = -f (σ (κ x) v) := rfl

/-- A conjugate-first sesquilinear form, regarded as a linear map into the Hermitian dual. -/
def hermitianDualMap (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] FullHermitianDual V :=
  b.flip

@[simp] theorem hermitianDualMap_apply (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (x y : V) :
    hermitianDualMap b y x = b x y := rfl

/-- Lie invariance is exactly equivariance of the map into the Hermitian dual. -/
theorem hermitianDualMap_intertwines_iff (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hi : Function.Involutive κ) :
    (∀ x v, hermitianDualMap b (σ x v) =
      fullHermitianDualAction σ κ hκ x (hermitianDualMap b v)) ↔
      ∀ x u v, b (σ x u) v = b u (-σ (κ x) v) := by
  constructor
  · intro h x u v
    have e := LinearMap.congr_fun (h (κ x) v) u
    simp only [hermitianDualMap_apply, fullHermitianDualAction_apply] at e
    rw [hi x] at e
    rw [map_neg]
    simpa only [neg_neg] using (congrArg Neg.neg e).symm
  · intro h x v
    apply LinearMap.ext
    intro u
    change b u (σ x v) = -b (σ (κ x) u) v
    have e := h (κ x) u v
    rw [hi x, map_neg] at e
    simpa only [neg_neg] using (congrArg Neg.neg e).symm

/-- Nondegeneracy makes the linear map of an invariant form into its dual injective. -/
theorem hermitianDualMap_injective (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) :
    Function.Injective (hermitianDualMap b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  exact hb.2 v (fun u ↦ LinearMap.congr_fun hv u)

end ClassicalFPP
