import Upq.Peel

/-! # Equivariance in the remaining positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Space
variable (L N) (f : L.Bundle →ₗ[ℂ] N.V)

theorem cons_swap (a : Indices d n) (i j : Fin d) (k : Fin n) :
    (Fin.cons k a : Indices (d+1) n) ∘ swap i.succ j.succ =
      Fin.cons k (a ∘ swap i j) := by
  funext l
  induction l using Fin.cases with
  | zero =>
    rw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
      (Fin.succ_ne_zero _).symm,Fin.cons_zero,Fin.cons_zero]
  | succ l =>
    rw [Function.comp_apply,(Fin.succ_injective _).swap_apply,Fin.cons_succ,Fin.cons_succ]
    rfl

theorem peel_swap (x : (L.power (d+1)).V) (i j : Fin d) :
    L.peel N f d (L.shuffle (swap i.succ j.succ) x) = N.shuffle (swap i j) (L.peel N f d x) := by
  apply N.entries_ext
  intro a
  rw [peel_entry,entry_shuffle,peel_entry]
  congr 1
  apply L.bundle_ext
  intro k
  rw [column_apply,column_apply,entry_shuffle,cons_swap]

variable (hf : ∀ i j v, N.E i j (f v) = f (L.defining.E i j v))
include hf

theorem peel_equiv (d : ℕ) (i j : Fin n) (x : (L.power (d+1)).V) :
    (N.power d).E i j (L.peel N f d x) = L.peel N f d ((L.power (d+1)).E i j x) := by
  induction d generalizing i j with
  | zero => rw [peel_zero,peel_zero]; exact hf _ _ _
  | succ d ih =>
    rw [peel_next,peel_next,← L.shuffle_equiv]
    exact tensor_equiv (L := L.power (d+1)) (N := N.power d) _ ih _ _ _

end Space
end Upq.Angular
