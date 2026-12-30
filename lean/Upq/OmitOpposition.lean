import Upq.RowContraction

/-! # The old opposition operator on the two summands of equation (50) -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Space
variable (hm : M.Rational) (A) (j)
include hm

theorem old_component (v : M.Bundle) :
    A.H (M.omitAt j) (M.component j v) =
    M.component j (A.H (M.defining.omitAt j) v) := by
  apply opposition_map (hm.defining.omitAt j) (hm.omitAt j)
  intro a b u
  change _ = M.component j (M.defining.E (j.succAbove a) (j.succAbove b) u)
  rw [defining_apply,if_neg (Fin.succAbove_ne _ _),add_zero]

theorem old_remainder (v : M.Bundle) :
    A.H (M.omitAt j).defining (M.remainder j v) =
    M.remainder j (A.H (M.defining.omitAt j) v) := by
  apply opposition_map (hm.defining.omitAt j) (hm.omitAt j).defining
  intro a b u
  apply (M.omitAt j).bundle_ext
  intro i
  rw [defining_apply,remainder_apply,remainder_apply,remainder_apply]
  change _ = M.component _ (M.defining.E (j.succAbove a) (j.succAbove b) u)
  rw [defining_apply]
  simp only [Fin.succAbove_right_injective.eq_iff]

theorem old_expansion (v : M.V) :
    A.H (M.omitAt j).defining (M.rowExpansion j v) =
    M.rowExpansion j (A.H (M.omitAt j) v) :=
  opposition_map (hm.omitAt j) (hm.omitAt j).defining (M.rowExpansion j)
    (expansion_equivariant hm j) A v

theorem old_contraction (v : (M.omitAt j).Bundle) :
    A.H (M.omitAt j) (M.rowContraction j v) =
    M.rowContraction j (A.H (M.omitAt j).defining v) :=
  opposition_map (hm.omitAt j).defining (hm.omitAt j) (M.rowContraction j)
    (contraction_equivariant hm j) A v

theorem old_zero (v : M.Bundle) :
    A.H (M.defining.omitAt j) v = 0 ↔
      A.H (M.omitAt j) (M.component j v) = 0 ∧
      A.H (M.omitAt j).defining (M.remainder j v) = 0 := by
  rw [old_component A j hm,old_remainder A j hm]
  constructor
  · intro h
    rw [h,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    apply M.separate j <;> rwa [map_zero]

end Space
end Upq.Angular
