import Upq.RadialSupport
import Upq.JointCovectors
import Mathlib.Tactic.LinearCombination

/-! # Factoring the quadratic on a covector fixed by the Casimir -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
open Hermitian
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Order n} {π : Fin n → Module.End ℂ V} {D E K : Module.End ℂ V}
    {ν h d : Fin n → ℝ} {r : ℝ} {f : V →ₗ[ℂ] ℂ} {c : ℂ}

theorem RadialBlocks.dual_quadratic (b : A.RadialBlocks π D E K ν h)
    (hk : ∀ x, f (K x) = f x) (hp : ∀ x, f (passagePoly D E r x) = c*f x)
    (x : V) :
    f (D (D x)) - f (D x) = ((r:ℂ)^2-r-c)*f x := by
  have h' := hp x
  rw [passage_expand b.difference,map_sub,map_sub,map_smul,map_smul,hk,
    smul_eq_mul,smul_eq_mul] at h'
  have he : f (D (D x)) = f (E (D x)) + f (D x) := by
    calc
      _ = f ((E+K) (D x)) := by rw [← b.difference]
      _ = _ := by rw [LinearMap.add_apply,map_add,hk]
  rw [he]
  linear_combination -h'

theorem BlockUpper.first_factor (b : A.BlockUpper π D d) (hπ : Resolution π)
    {i} (hi : A.FirstBlock π f i)
    (hp : ∀ x, f (D (D x)) - f (D x) = c*f x) :
    c = (d i:ℂ)^2-d i := by
  have h₁ (j) (hj : A.earlier j i) (x) : (f ∘ₗ D) (π j x) = 0 := by
    rw [comp_apply,b.dual_at hπ (fun k hk ↦ hi.2 k (lt_trans hk hj)),hi.2 j hj,mul_zero]
  obtain ⟨x,hx⟩ := hi.1
  have he : f (D (D (π i x))) = (d i:ℂ)*f (D (π i x)) := b.dual_at hπ h₁ x
  apply mul_right_cancel₀ hx
  rw [← hp,he,b.dual_at hπ hi.2]
  ring

theorem BlockUpper.linear_factor [FiniteDimensional ℂ V] (b : A.BlockUpper π D d)
    (hπ : Resolution π) (hd : ∀ i, 1 ≤ d i) {i} (hi : A.FirstBlock π f i)
    (hp : ∀ x, f (D (D x)) - f (D x) = c*f x) :
    ∀ x, f (D x) = (d i:ℂ)*f x := by
  rw [b.first_factor hπ hi hp] at hp
  intro x
  obtain ⟨y,rfl⟩ := b.surjective hπ (1-d i) (fun j ↦ by linarith [hd i,hd j]) x
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    smul_eq_mul]
  push_cast
  linear_combination -hp y

end Upq.Angular.Order
