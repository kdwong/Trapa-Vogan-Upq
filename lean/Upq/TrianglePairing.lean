import Upq.Triangles

/-! # The Riesz identification for the individual triangles -/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n : ℕ} (A : Order n) {L : Space n} (hl : L.Rational) (x : L.Bundle)
include hl

theorem pairing_U (i : Fin n) (v : L.V) (z : ℝ) :
    ⟪L.component i (A.U L z x),v⟫_ℂ =
      -((((A.row i).u : ℂ) - z) * ⟪L.component i x,v⟫_ℂ +
        ∑ j, if A.earlier j i then ⟪L.component j x,L.E i j v⟫_ℂ else 0) := by
  rw [U,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    below_apply,inner_sub_left,inner_smul_left,inner_add_left,inner_smul_left,sum_inner,
    Complex.conj_ofReal,map_intCast]
  have he : (∑ j, ⟪if A.earlier j i then L.E j i (L.component j x) else 0,v⟫_ℂ) =
      ∑ j, if A.earlier j i then ⟪L.component j x,L.E i j v⟫_ℂ else 0 := by
    apply sum_congr rfl
    intro j _
    split <;> simp [hl.hermitian]
  rw [he]
  ring

theorem pairing_T (i : Fin n) (v : L.V) (z : ℝ) :
    ⟪L.component i (A.T L z x),v⟫_ℂ =
      -((((A.row i).v : ℂ) - z) * ⟪L.component i x,v⟫_ℂ +
        ∑ j, if A.earlier i j then ⟪L.component j x,L.E i j v⟫_ℂ else 0) := by
  rw [T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,
    above_apply,inner_sub_left,inner_smul_left,inner_add_left,inner_smul_left,sum_inner,
    Complex.conj_ofReal,map_intCast]
  have he : (∑ j, ⟪if A.earlier i j then L.E j i (L.component j x) else 0,v⟫_ℂ) =
      ∑ j, if A.earlier i j then ⟪L.component j x,L.E i j v⟫_ℂ else 0 := by
    apply sum_congr rfl
    intro j _
    split <;> simp [hl.hermitian]
  rw [he]
  ring

end Upq.Angular.Order
