import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Module
namespace ClassicalFPP.RationalComodule

variable {B : Type*} [CommRing B] [Algebra ℂ B]

theorem shift_derivation_mul (D : Derivation ℂ B B) (a b : ℂ) (x y : B) :
    (D.toLinearMap - (a + b) • 1) (x * y) =
      (D.toLinearMap - a • 1) x * y + x * (D.toLinearMap - b • 1) y := by
  have hs (z : ℂ) (w : B) : (z • (1 : Module.End ℂ B)) w = z • w := rfl
  simp only [LinearMap.sub_apply, hs]
  change D (x * y) - (a + b) • (x * y) =
    (D x - a • x) * y + x * (D y - b • y)
  rw [D.leibniz]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_add]
  ring

private theorem shift_pow_kills_product (D : Derivation ℂ B B) (a b : ℂ) :
    ∀ (m n : ℕ) (x y : B), ((D.toLinearMap - a • 1) ^ m) x = 0 →
      ((D.toLinearMap - b • 1) ^ n) y = 0 →
      ((D.toLinearMap - (a + b) • 1) ^ (m + n)) (x * y) = 0 := by
  intro m
  induction m with
  | zero =>
      intro n x y hx _
      have h : x = 0 := by simpa using hx
      rw [h, zero_mul, map_zero]
  | succ m hm =>
      intro n
      induction n with
      | zero =>
          intro x y _ hy
          have h : y = 0 := by simpa using hy
          rw [h, mul_zero, map_zero]
      | succ n hn =>
          intro x y hx hy
          let A := D.toLinearMap - a • (1 : End ℂ B)
          let E := D.toLinearMap - b • (1 : End ℂ B)
          let F := D.toLinearMap - (a + b) • (1 : End ℂ B)
          have hx' : (A ^ m) (A x) = 0 := by
            rwa [← Module.End.mul_apply, ← pow_succ]
          have hy' : (E ^ n) (E y) = 0 := by
            rwa [← Module.End.mul_apply, ← pow_succ]
          change (F ^ (m + 1 + n + 1)) (x * y) = 0
          rw [pow_succ, Module.End.mul_apply]
          change (F ^ (m + 1 + n)) (F (x * y)) = 0
          rw [show F (x * y) = A x * y + x * E y from shift_derivation_mul D a b x y,
            map_add]
          have h₁ : (F ^ (m + (n + 1))) (A x * y) = 0 := hm (n + 1) (A x) y hx' hy
          have h₂ : (F ^ (m + 1 + n)) (x * E y) = 0 := hn x (E y) hx hy'
          rw [h₂, add_zero, show m + 1 + n = m + (n + 1) by omega]
          exact h₁

/-- Generalized degrees of a derivation add under multiplication. -/
theorem product_mem_tangentGenEigenspace (D : Derivation ℂ B B)
    (a b : ℂ) {x y : B}
    (hx : x ∈ Module.End.maxGenEigenspace D.toLinearMap a)
    (hy : y ∈ Module.End.maxGenEigenspace D.toLinearMap b) :
    x * y ∈ Module.End.maxGenEigenspace D.toLinearMap (a + b) := by
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
    ⟨m + n, shift_pow_kills_product D a b m n x y hm hn⟩

end ClassicalFPP.RationalComodule
