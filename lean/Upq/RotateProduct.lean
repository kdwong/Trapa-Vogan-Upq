import TauCeti.Data.Fin.Basic
import Upq.FusionRestriction

/-! # Cyclically moving the extra tensor position to the end -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

include h

theorem list_action (i j : Fin (d+1)) (e : Perm (Fin (d+1))) (l : List (Fin (d+1))) (x : V) :
    J i j ((l.map fun k ↦ B (e k) k.val).prod x) =
      (l.map fun k ↦ B ((swap i j * e) k) k.val).prod (J i j x) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,h.action,ih,Perm.mul_apply]

theorem reordered {x : V} (hx : x ∈ Fixed J) (e : Perm (Fin (d+1))) :
    products (fun i ↦ B (e i)) x = products B x := by
  induction e using Perm.swap_induction_on with
  | one => rfl
  | swap_mul e i j hij ih =>
    have he := h.list_action i j e (List.finRange _) x
    simp only [products,List.ofFn_eq_map] at ih ⊢
    rw [ih,hx _ _ hij] at he
    refine he.symm.trans ?_
    simpa only [products,List.ofFn_eq_map] using h.preserves hx i j hij

theorem last_product {x : V} (hx : x ∈ Fixed J) :
    laterProduct B (B 0 d x) = products B x := by
  have he := h.reordered hx (finRotate (d+1))
  rw [products,List.ofFn_succ',List.prod_concat,Module.End.mul_apply,finRotate_last,Fin.val_last]
    at he
  simp only [Fin.finRotate_castSucc,Fin.val_castSucc] at he
  exact he

end Fusion
end Upq.Hermitian
