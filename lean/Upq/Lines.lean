import Upq.PeelLine

/-! # Ordered products of linear factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}

namespace Order
variable (A) (L) (u)

def lines : {d : ℕ} → (Fin d → ℝ) → Module.End ℂ (L.power d).V
  | 0,_ => 1
  | d+1,t => (List.ofFn (fun i : Fin (d+1) ↦ A.line L u i (t i))).prod

def later (t : Fin d → ℝ) : Module.End ℂ (L.power (d+1)).V :=
  (List.ofFn (fun i : Fin d ↦ A.line L u i.succ (t i))).prod

theorem lines_first (t : Fin (d+1) → ℝ) (x : (L.power (d+1)).V) :
    A.lines L u t x = A.down (L.power d) u (t 0) (A.later L u (t ∘ Fin.succ) x) := by
  rw [lines,List.ofFn_succ,List.prod_cons,Module.End.mul_apply,line_first]
  rfl

theorem later_weight (hl : L.Rational) (t : Fin d → ℝ) {x : (L.power (d+1)).V}
    (hx : x ∈ (L.power (d+1)).weight η) :
    A.later L u t x ∈ (L.power (d+1)).weight η := by
  rw [later,List.ofFn_eq_map]
  generalize List.finRange d = l
  induction l with
  | nil => exact hx
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact A.line_weight L u hl ih i.succ (t i)

theorem lines_weight (hl : L.Rational) (t : Fin d → ℝ) {x : (L.power d).V}
    (hx : x ∈ (L.power d).weight η) :
    A.lines L u t x ∈ (L.power d).weight η := by
  cases d with
  | zero => exact hx
  | succ d =>
    rw [lines_first]
    exact A.down_weight _ _ (hl.power d) (A.later_weight L u hl (t ∘ Fin.succ) hx)

theorem peel_later (N : Space n) (f : L.Bundle →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.defining.E i j v))
    (t : Fin d → ℝ) (x : (L.power (d+1)).V) :
    L.peel N f d (A.later L u t x) = A.lines N u t (L.peel N f d x) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [later,lines]
    exact map_prod_apply _ (fun i ↦ L.peel_line N f hf A u i (t i)) x

def rising (z : ℝ) (d : ℕ) := A.lines L u (d := d) (fun i ↦ z+i.val)
def falling (z : ℝ) (d : ℕ) := A.lines L u (d := d) (fun i ↦ z+i.rev.val)

theorem falling_first (z : ℝ) (x : (L.power (d+1)).V) :
    A.falling L u z (d+1) x =
      A.down (L.power d) u (z+d) (A.later L u (fun i ↦ z+i.rev.val) x) := by
  rw [falling,lines_first,Fin.rev_zero,Fin.val_last]
  simp only [Function.comp_def,Fin.rev_succ,Fin.val_castSucc]

end Order
end Upq.Angular
