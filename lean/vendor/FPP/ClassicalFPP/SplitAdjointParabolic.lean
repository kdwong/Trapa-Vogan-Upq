import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-! The nonnegative adjoint algebra and the compact tangent sum of a real grading. -/

noncomputable section
open LieAlgebra

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The sum of the real nonnegative adjoint eigenspaces of `H`. -/
def nonnegativeAdjointSubalgebra (H : g) : LieSubalgebra ℂ g where
  toSubmodule := ⨆ r : {r : ℝ // 0 ≤ r}, (LieAlgebra.ad ℂ g H).eigenspace (r.val : ℂ)
  lie_mem' := by
    intro x y hx hy
    let U : Submodule ℂ g := ⨆ r : {r : ℝ // 0 ≤ r},
      (LieAlgebra.ad ℂ g H).eigenspace (r.val : ℂ)
    change ⁅x, y⁆ ∈ U
    induction hx using Submodule.iSup_induction' with
    | zero => rw [zero_lie]; exact U.zero_mem
    | add x z _ _ hx hz => rw [add_lie]; exact U.add_mem hx hz
    | mem r x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => rw [lie_zero]; exact U.zero_mem
      | add y z _ _ hy hz => rw [lie_add]; exact U.add_mem hy hz
      | mem s y hy =>
        apply Submodule.mem_iSup_of_mem ⟨r.val + s.val, add_nonneg r.property s.property⟩
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅H, ⁅x, y⁆⁆ = ((r.val + s.val : ℝ) : ℂ) • ⁅x, y⁆
        have hx' : ⁅H, x⁆ = (r.val : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
        have hy' : ⁅H, y⁆ = (s.val : ℂ) • y := Module.End.mem_eigenspace_iff.mp hy
        rw [leibniz_lie, hx', hy', smul_lie, lie_smul, Complex.ofReal_add, add_smul]

/-- Lie equivalences carry the nonnegative adjoint algebra to the one
defined by the image of the grading element. -/
theorem map_mem_nonnegativeAdjoint
    {g' : Type*} [LieRing g'] [LieAlgebra ℂ g']
    (e : g ≃ₗ⁅ℂ⁆ g') (H : g) {X : g} (hX : X ∈ nonnegativeAdjointSubalgebra H) :
    e X ∈ nonnegativeAdjointSubalgebra (e H) := by
  change X ∈ ⨆ r : {r : ℝ // 0 ≤ r}, (LieAlgebra.ad ℂ g H).eigenspace (r.val : ℂ) at hX
  induction hX using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact (nonnegativeAdjointSubalgebra (e H)).zero_mem
  | add X Y _ _ hX hY => rw [map_add]; exact (nonnegativeAdjointSubalgebra (e H)).add_mem hX hY
  | mem r X hr =>
    apply Submodule.mem_iSup_of_mem r
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅e H, e X⁆ = (r.val : ℂ) • e X
    have h : ⁅H, X⁆ = (r.val : ℂ) • X := Module.End.mem_eigenspace_iff.mp hr
    simpa only [e.map_lie, map_smul] using congrArg e h

theorem map_nonnegativeAdjoint_eq {g' : Type*} [LieRing g'] [LieAlgebra ℂ g']
    (e : g ≃ₗ⁅ℂ⁆ g') (H : g) :
    (nonnegativeAdjointSubalgebra H).map e.toLieHom = nonnegativeAdjointSubalgebra (e H) := by
  ext y
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact map_mem_nonnegativeAdjoint e H hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa only [e.symm_apply_apply] using map_mem_nonnegativeAdjoint e.symm (e H) hy

/-- An involution negating the grading exchanges opposite real
adjoint eigenspaces. -/
theorem involution_maps_adjoint_eigenvector
    (θ : g ≃ₗ⁅ℂ⁆ g) (H : g) (hH : θ H = -H)
    (r : ℝ) (x : g) (hx : x ∈ (LieAlgebra.ad ℂ g H).eigenspace (r : ℂ)) :
    θ x ∈ (LieAlgebra.ad ℂ g H).eigenspace ((-r : ℝ) : ℂ) := by
  have he := congrArg θ (Module.End.mem_eigenspace_iff.mp hx)
  change θ ⁅H, x⁆ = θ ((r : ℂ) • x) at he
  rw [θ.map_lie, hH, neg_lie, map_smul] at he
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅H, θ x⁆ = ((-r : ℝ) : ℂ) • θ x
  simpa only [Complex.ofReal_neg, neg_smul] using neg_eq_iff_eq_neg.mp he

/-- If real adjoint eigenvectors span and the involution negates the
grading, the nonnegative adjoint algebra and the fixed algebra span. -/
theorem nonnegativeAdjoint_sup_fixed_eq_top
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ) (H : g) (hH : θ H = -H)
    (hspan : (⨆ r : ℝ, (LieAlgebra.ad ℂ g H).eigenspace (r : ℂ)) = ⊤) :
    (nonnegativeAdjointSubalgebra H).toSubmodule ⊔ Module.End.eigenspace θ.toLinearMap 1 = ⊤ := by
  apply top_unique
  rw [← hspan]
  refine iSup_le fun r x hx ↦ ?_
  by_cases hr : 0 ≤ r
  · exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨r, hr⟩ hx)
  · have ht : θ x ∈ nonnegativeAdjointSubalgebra H :=
      Submodule.mem_iSup_of_mem ⟨-r, (neg_pos.mpr (lt_of_not_ge hr)).le⟩
        (involution_maps_adjoint_eigenvector θ H hH r x hx)
    have hf : x + θ x ∈ Module.End.eigenspace θ.toLinearMap 1 := by
      apply Module.End.mem_eigenspace_iff.mpr
      change θ (x + θ x) = (1 : ℂ) • (x + θ x)
      rw [map_add, hθ, one_smul, add_comm]
    exact Submodule.mem_sup.mpr ⟨-θ x, neg_mem ht, x + θ x, hf, by abel⟩

end ClassicalFPP
