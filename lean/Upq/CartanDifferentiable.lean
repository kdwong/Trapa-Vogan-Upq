import Upq.CartanDrift

/-! # Differentiability of the graph and its symmetric kernel -/

noncomputable section
open ClassicalFPP Matrix Finset
open scoped ComplexConjugate Matrix Classical
namespace Upq.Cartan
variable {p q : ℕ}

variable {γ : ℝ → RealGroup p q} {X : LieMatrix p q} {t : ℝ}
namespace Tangent
variable (h : Tangent γ X t)
include h

theorem diff_graph (i j : Index p q) :
    DifferentiableAt ℝ (fun z ↦ graph (γ z) i j) t := by
  have hin (k l) : DifferentiableAt ℝ (fun z ↦ incoming (γ z) k l) t := by
    cases k with
    | inl k => cases l <;> exact differentiableAt_const _
    | inr k => cases l <;> exact (h _ _).differentiableAt
  have hout (k l) : DifferentiableAt ℝ (fun z ↦ outgoing (γ z) k l) t := by
    cases k with
    | inl k => cases l <;> exact (h _ _).differentiableAt
    | inr k => cases l <;> exact differentiableAt_const _
  simp only [graph,Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hout i k).mul
    (diff_inv (A := fun z ↦ incoming (γ z)) hin (incoming_unit _) _ _)

theorem diff_kernel (i j : Both p q) :
    DifferentiableAt ℝ (fun z ↦ kernel (γ z) i j) t := by
  simp only [kernel,submatrix_apply]
  cases exchange i <;> cases exchange j <;>
    simp only [joint,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      transpose_apply,conjTranspose_apply] <;>
      first | exact differentiableAt_const _ | exact (h.diff_graph _ _).star

end Tangent
end Upq.Cartan
end
