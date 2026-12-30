import Upq.LayerMap
import Upq.Lines

/-! # Including the old indices in the defining tensor factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

namespace LayerMap
variable (F : LayerMap L M b)

def into : L.Bundle →ₗ[ℂ] M.Bundle :=
  M.assemble (Fin.cons (α := fun _ ↦ L.Bundle →ₗ[ℂ] M.V) 0
    (fun i ↦ F.f ∘ₗ L.component i))

@[simp] theorem into_zero (x : L.Bundle) : M.component 0 (F.into x) = 0 := by
  simp [into,assemble_apply]

@[simp] theorem into_old (x : L.Bundle) (i : Fin n) :
    M.component i.succ (F.into x) = F.f (L.component i x) := by
  simp [into,assemble_apply]

def next : LayerMap L.defining M.defining b where
  f := F.into
  old := by
    intro i j x
    apply M.bundle_ext
    intro k
    induction k using Fin.cases with
    | zero => simp [M.defining_apply]
    | succ k =>
      simp only [M.defining_apply,into_old,F.old,L.defining_apply,map_add,Fin.succ_inj,
        apply_ite F.f,map_zero]
  first := by
    intro x
    apply M.bundle_ext
    intro k
    induction k using Fin.cases with
    | zero => simp [M.defining_apply]
    | succ k =>
      rw [M.defining_apply,into_old,F.first,if_neg (Fin.succ_ne_zero k).symm,
        add_zero,map_smul,into_old]

def expand : (d : ℕ) → LayerMap (L.power d) (M.power d) b
  | 0 => F
  | d+1 => (expand d).next

theorem expand_next (x : (L.power (d+1)).V) :
    (F.expand (d+1)).f x = (F.expand d).into x := rfl

end LayerMap
end Upq.Angular.Space
