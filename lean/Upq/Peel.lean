import Upq.Line

/-! # Acting on the first defining factor and on the final representation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Space
variable (L N)

def column (a : Indices d n) : (L.power (d+1)).V →ₗ[ℂ] L.Bundle :=
  L.assemble fun i ↦ L.entry (Fin.cons i a)

theorem column_apply (a : Indices d n) (x : (L.power (d+1)).V) (i : Fin n) :
    L.component i (L.column a x) = L.entry (Fin.cons i a) x := rfl

def peel (f : L.Bundle →ₗ[ℂ] N.V) (d : ℕ) :
    (L.power (d+1)).V →ₗ[ℂ] (N.power d).V :=
  N.fill fun a ↦ f ∘ₗ L.column a

theorem peel_entry (f : L.Bundle →ₗ[ℂ] N.V) (a : Indices d n) (x : (L.power (d+1)).V) :
    N.entry a (L.peel N f d x) = f (L.column a x) := N.entry_fill _ _ _

theorem peel_zero (f : L.Bundle →ₗ[ℂ] N.V) (x : L.Bundle) :
    L.peel N f 0 x = f x := by
  have h : L.column (d := 0) Fin.elim0 x = x := by
    apply L.bundle_ext
    intro i
    rw [column_apply,entry_cons]
    rfl
  exact (L.peel_entry N f (d := 0) Fin.elim0 x).trans (congrArg f h)

theorem two_labels (i j : Fin n) (a : Indices d n) :
    (Fin.cons i (Fin.cons j a) : Indices (d+2) n) ∘ swap 0 (Fin.succ 0) =
    Fin.cons j (Fin.cons i a) := by
  funext k
  induction k using Fin.cases with
  | zero => simp
  | succ k =>
    induction k using Fin.cases with
    | zero => simp
    | succ k =>
      rw [Function.comp_apply,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne (Fin.succ_ne_zero k))]
      simp

theorem peel_next (f : L.Bundle →ₗ[ℂ] N.V) (x : (L.power (d+2)).V) :
    L.peel N f (d+1) x =
      (L.power (d+1)).tensorMap (N.power d) (L.peel N f d)
        (L.shuffle (swap 0 (Fin.succ 0)) x) := by
  apply (N.power d).bundle_ext
  intro i
  apply N.entries_ext
  intro a
  rw [← entry_cons,peel_entry,tensor_component,peel_entry]
  congr 1
  apply L.bundle_ext
  intro j
  rw [column_apply,column_apply,← entry_cons,entry_shuffle,two_labels]

end Space
end Upq.Angular
