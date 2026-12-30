import ClassicalFPP.SectionSixNilradical
import Mathlib.Algebra.Lie.Weights.Cartan

/-! Generalized Cartan weights detected by actual matrix entries. -/

noncomputable section
open LieAlgebra LieModule Module Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem linearFunctional_shift_pow {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.End ℂ M) (f : M →ₗ[ℂ] ℂ) (a z : ℂ)
    (hf : ∀ x, f (A x) = a * f x) (k : ℕ) (x : M) :
    f (((A - z • (1 : Module.End ℂ M)) ^ k) x) = (a - z) ^ k * f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, smul_eq_mul, hf]
    rw [ih, pow_succ']
    ring

theorem linearFunctional_generalized_eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.End ℂ M) (f : M →ₗ[ℂ] ℂ) (a z : ℂ)
    (hf : ∀ x, f (A x) = a * f x) (x : M) (hfx : f x ≠ 0)
    (hgen : ∃ k : ℕ, ((A - z • (1 : Module.End ℂ M)) ^ k) x = 0) : a = z := by
  obtain ⟨k, hk⟩ := hgen
  have he := congrArg f hk
  rw [linearFunctional_shift_pow A f a z hf, map_zero] at he
  by_contra haz
  exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr haz)) hfx he

variable {H M J : Type*} [LieRing H] [LieAlgebra ℂ H] [LieRing.IsNilpotent H]
  [AddCommGroup M] [Module ℂ M] [LieRingModule H M] [LieModule ℂ H M]
  [Fintype J] [DecidableEq J]

theorem matrix_genWeight_entry (F : M →ₗ[ℂ] Matrix J J ℂ)
    (w : J → H →ₗ[ℂ] ℂ)
    (hF : ∀ T x i j, F ⁅T, x⁆ i j = (w i T - w j T) * F x i j)
    (χ : H → ℂ) (x : M) (hx : x ∈ LieModule.genWeightSpace M χ)
    (i j : J) (hij : F x i j ≠ 0) : ∀ T, χ T = w i T - w j T := by
  intro T
  let f : M →ₗ[ℂ] ℂ := (Matrix.entryLinearMap ℂ ℂ i j).comp F
  have hf : ∀ y, f (LieModule.toEnd ℂ H M T y) = (w i T - w j T) * f y :=
    fun y ↦ hF T y i j
  have hfx : f x ≠ 0 := hij
  exact (linearFunctional_generalized_eigenvalue (LieModule.toEnd ℂ H M T) f
    (w i T - w j T) (χ T) hf x hfx ((LieModule.mem_genWeightSpace M χ x).mp hx T)).symm

theorem exists_matrix_weight_entry (F : M →ₗ[ℂ] Matrix J J ℂ)
    (hFinj : Function.Injective F) (w : J → H →ₗ[ℂ] ℂ)
    (hF : ∀ T x i j, F ⁅T, x⁆ i j = (w i T - w j T) * F x i j)
    (χ : LieModule.Weight ℂ H M) :
    ∃ x ∈ LieModule.genWeightSpace M χ, ∃ i j, F x i j ≠ 0 ∧ ∀ T, χ T = w i T - w j T := by
  obtain ⟨x, hx, hx0⟩ := χ.exists_ne_zero
  have hmat : F x ≠ 0 := by
    intro hz
    exact hx0 (hFinj (by simpa only [map_zero] using hz))
  have hentry : ∃ i j, F x i j ≠ 0 := by
    by_contra! h
    exact hmat (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hentry
  exact ⟨x, hx, i, j, hij, matrix_genWeight_entry F w hF χ x hx i j hij⟩

end ClassicalFPP.SectionSix
