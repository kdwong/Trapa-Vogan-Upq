import AlgebraicFPP.BalancedCoupledEigen
import AlgebraicFPP.BalancedTraceSign

/-! The positive coefficient of the two successive transitions across a spectral boundary. -/
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace ClassicalFPP
namespace BalancedTrace

variable {ι : Type} [Fintype ι] [LinearOrder ι]
local notation "D" => ι → ℝ
local notation "V" => (ι → ℝ) × (ι → ℝ)

variable {x : ι → ℝ} {a : ℝ} {i : ι}

/-- Sandwiching the target projection between two copies of the
same spectral polynomial gives a strictly positive angular coefficient.
The invariant Hermitian form has the opposite sign on this term. -/
theorem Boundary.coupled_value (h : Boundary x i) (ha : 0 ≤ a) (ha' : a < x i)
    (F : Module.End ℝ (V))
    (hl : ∀ z, coupled x a (F z) = x i • F z)
    (hr : ∀ z, F (coupled x a z) = x i • F z)
    (hn : source (F (1,0)) ≠ 0) :
    0 < source (F (target (F (1,0)))) := by
  let s := x i
  let c := source (F (1,0))
  let R := source.comp F
  let u := F (1,0)
  have hc : R (1,0) = c := rfl
  have hc' : total u.1 = c := rfl
  obtain ⟨h₁,h₂⟩ := coupled_kernel (hl (1,0))
  change equation x a s u.1 = (-((s-a)*total u.1)) • (1 : D) at h₁
  rw [hc'] at h₁
  obtain ⟨h₃,h₄⟩ := coupled_cokernel (x := x) (a := a) (s := s) R (by
    intro z
    change source (F (coupled x a z)) = _
    rw [hr,map_smul,smul_eq_mul]
    rfl)
  obtain ⟨v,_,w,_,hv,hw,hneg⟩ := h.negative_in_subspace ha ha' ⊤
    (fun _ _ ↦ Submodule.mem_top) Submodule.mem_top
  have hu : u.1 = (-((s-a)*c)) • v := by
    apply h.injective ha'
    rw [h₁,map_smul,hv]
  have hv' := h₄ w
  rw [hw,hc] at hv'
  have hst : (s-a)^2 * R (0,u.2) = R (step x a u.1,0) := by
    change _ = R (second x a (first x a u.1),0)
    change first x a u.1 = (s-a) • u.2 at h₂
    rw [h₂,h₃,show ((0 : D),(s-a) • u.2) = (s-a) • ((0,u.2) : V) by simp,
      map_smul,smul_eq_mul]
    ring
  have he : R (step x a u.1,0) =
      ((s-a)*(s+a-1)) * R (u.1,0) + ((s-a)*c) * c := by
    have e := h₄ u.1
    have hj : (equation x a s u.1,(0 : D)) =
        ((s-a)*(s+a-1)) • ((u.1,0) : V) - (step x a u.1,0) := by
      rw [equation_apply]
      apply Prod.ext <;> simp
    rw [hj,map_sub,map_smul,smul_eq_mul,hc,hc'] at e
    linarith
  rw [he,hu,show ((-((s-a)*c)) • v,(0 : D)) = (-((s-a)*c)) • ((v,0) : V) by simp,
    map_smul,smul_eq_mul,hv'] at hst
  have heq : R (0,u.2) = c^2 * (((s-a)*(s+a-1)) * total w - total v) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ha'.ne'))
    have hv₀ : (s-a) * total v = -1 := h.total_solution hv
    linear_combination hst + (s-a)*c^2 * hv₀
  change 0 < R (0,u.2)
  rw [heq]
  exact mul_pos (sq_pos_of_ne_zero hn) (sub_pos.mpr (sub_neg.mp hneg))

end BalancedTrace

end ClassicalFPP
