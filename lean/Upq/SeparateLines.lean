import Upq.SeparateColumn

/-! # Removing the triangular product at the lower endpoint -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem separate_line (A : Order n) (hl : L.Rational) {z : ℝ}
    (hd : GoodDiagonal v w N z) {T : ℕ → ℕ → (L.power (d+1)).V →ₗ[ℂ] V} (i : Fin (d+1))
    (h : Swept N ((L.power (d+1)).weight η)
      (fun p q ↦ T p q ∘ₗ A.line L (v + displace w p q) i z)) :
    Swept N ((L.power (d+1)).weight η) T := by
  let f := L.shuffle (swap 0 i)
  have he (x : (L.power (d+1)).V) : f (f x) = x := by
    unfold f
    rw [L.shuffle_product,swap_mul_self,L.shuffle_one]
  have h' : Swept N ((L.power d).defining.weight η)
      (fun p q ↦ (T p q ∘ₗ f) ∘ₗ A.down (L.power d) (v + displace w p q) z) := by
    intro x hx
    have hm := h (f x) (L.shuffle_weight _ hx)
    change Separate N (fun p q ↦ T p q (f (A.down (L.power d) (v + displace w p q) z (f (f x))))) at hm
    simp only [he] at hm
    exact hm
  intro x hx
  have hs := A.separate_down (hl.power d) hd h' (f x) (L.shuffle_weight _ hx)
  simp only [comp_apply,he] at hs
  exact hs

theorem separate_lines (A : Order n) (hl : L.Rational) {s : Fin d → ℝ}
    (hd : ∀ i, GoodDiagonal v w N (s i)) {T : ℕ → ℕ → (L.power d).V →ₗ[ℂ] V}
    (h : Swept N ((L.power d).weight η)
      (fun p q ↦ T p q ∘ₗ A.lines L (v + displace w p q) s)) :
    Swept N ((L.power d).weight η) T := by
  cases d with
  | zero => exact h
  | succ d =>
    simp only [lines,List.ofFn_eq_map] at h
    generalize List.finRange (d+1) = l at h
    induction l generalizing T with
    | nil => exact h
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons] at h
      exact A.separate_line hl (hd i) i (ih (T := fun p q ↦
        T p q ∘ₗ A.line L (v + displace w p q) i (s i)) h)

end Order
end Upq.Angular
