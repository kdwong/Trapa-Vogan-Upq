import Upq.TensorPower

/-! # The inner product and compact differential in tensor coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} (L : Space n)

theorem power_inner (x y : (L.power d).V) :
    ⟪x,y⟫_ℂ = ∑ a, ⟪L.entry a x,L.entry a y⟫_ℂ := by
  induction d with
  | zero =>
    rw [Fintype.sum_unique]
    rfl
  | succ d ih =>
    rw [(L.power d).bundle_inner,
      ← (Fin.consEquiv fun _ : Fin (d+1) ↦ Fin n).sum_comp,
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ih]
    apply sum_congr rfl
    intro a _
    change _ = ⟪L.entry (Fin.cons i a) x,L.entry (Fin.cons i a) y⟫_ℂ
    rw [entry_cons,entry_cons]

theorem entry_unit (i j : Fin n) (a : Indices d n) (x : (L.power d).V) :
    L.entry a ((L.power d).E i j x) = L.E i j (L.entry a x) +
      ∑ k, if i = a k then L.entry (Function.update a k j) x else 0 := by
  induction d with
  | zero =>
    rw [Finset.sum_of_isEmpty,add_zero]
    rfl
  | succ d ih =>
    rw [entry_next,defining_apply,map_add,ih,Fin.sum_univ_succ,L.entry_next a x,
      L.entry_next (Function.update _ 0 _),Function.update_self,Fin.tail_update_zero]
    have e (k : Fin d) : L.entry (Function.update a k.succ j) x =
        L.entry (Function.update (Fin.tail a) k j) ((L.power d).component (a 0) x) := by
      rw [entry_next,Fin.tail_update_succ,Function.update_of_ne (Fin.succ_ne_zero k).symm]
    simp only [e,Fin.tail,apply_ite (L.entry _),map_zero]
    exact (add_right_comm _ _ _).trans (add_assoc _ _ _)

end Upq.Angular.Space
