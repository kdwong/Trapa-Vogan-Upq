import Upq.OmitAt
import Upq.CompactKAction

/-! # The rectangular maps in equation (50) -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Space
variable (M) (j)

def rowContraction : (M.omitAt j).Bundle →ₗ[ℂ] M.V :=
  ∑ i, M.E (j.succAbove i) j ∘ₗ (M.omitAt j).component i

def rowExpansion : M.V →ₗ[ℂ] (M.omitAt j).Bundle :=
  (M.omitAt j).assemble fun i ↦ M.E j (j.succAbove i)

theorem contraction_apply (q : (M.omitAt j).Bundle) :
    M.rowContraction j q =
      ∑ i, M.E (j.succAbove i) j ((M.omitAt j).component i q) := by
  simp only [rowContraction,LinearMap.sum_apply,comp_apply]

theorem expansion_apply (p : M.V) (i : Fin n) :
    (M.omitAt j).component i (M.rowExpansion j p) = M.E j (j.succAbove i) p := rfl

variable {M} {j} (hm : M.Rational)
include hm

theorem row_pair (j : Fin (n+1)) (p : M.V) (q : (M.omitAt j).Bundle) :
    ⟪M.rowContraction j q,p⟫_ℂ = ⟪q,M.rowExpansion j p⟫_ℂ := by
  rw [contraction_apply,sum_inner,(M.omitAt j).bundle_inner]
  exact sum_congr rfl fun i _ ↦ hm.hermitian _ _ _ _

theorem expansion_equivariant (j : Fin (n+1)) (a b : Fin n) (v : M.V) :
    (M.omitAt j).defining.E a b (M.rowExpansion j v) =
    M.rowExpansion j ((M.omitAt j).E a b v) := by
  apply (M.omitAt j).bundle_ext
  intro i
  rw [defining_apply,expansion_apply,expansion_apply,expansion_apply]
  have h := hm.bracket (j.succAbove a) (j.succAbove b) j (j.succAbove i) v
  simp only [Fin.succAbove_ne,if_false,Fin.succAbove_right_injective.eq_iff,zero_sub] at h
  exact add_eq_of_eq_sub ((sub_eq_iff_eq_add.mp h).trans (by rw [sub_eq_add_neg,add_comm (-_)]))

theorem contraction_equivariant (j : Fin (n+1)) (a b : Fin n)
    (v : (M.omitAt j).Bundle) :
    (M.omitAt j).E a b (M.rowContraction j v) =
    M.rowContraction j ((M.omitAt j).defining.E a b v) := by
  apply ext_inner_right ℂ
  intro w
  rw [(hm.omitAt j).hermitian,row_pair hm,row_pair hm,(hm.omitAt j).defining.hermitian,
    expansion_equivariant hm]

end Space
end Upq.Angular
