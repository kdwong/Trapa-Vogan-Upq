import Upq.RisingSymmetry

/-! # Linear products preserve alternating tensors at successive decreasing arguments -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

theorem LinearExchange.neg_pair (he : A.LinearExchange u) (hl : L.Rational)
    (hij : i.val+1 = j.val) (hx : x ∈ (L.power (d+1)).weight A.γ)
    (hs : L.shuffle (swap i j) x = -x) (z : ℝ) :
    L.shuffle (swap i j) (A.line L u i (z-i.val) (A.line L u j (z-j.val) x)) =
    -(A.line L u i (z-i.val) (A.line L u j (z-j.val) x)) := by
  have h := he hl (show i ≠ j by omega) hx (z-i.val) (z-j.val)
  have e : ((↑(z-i.val:ℝ):ℂ) - ↑(z-j.val:ℝ)) = 1 := by rw [← hij]; push_cast; ring
  rw [Angular.difference,e,hs,one_smul,one_smul,map_neg,map_neg,add_neg_cancel,sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem LinearExchange.alternating (he : A.LinearExchange u) (hl : L.Rational)
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) (hs : L.Signed (d := d) (-1) x)
    (z : ℝ) : L.Signed (d := d) (-1) (A.lines L u (fun i : Fin d ↦ z-i.val) x) := by
  cases d with
  | zero => exact hs
  | succ d =>
    refine signed_lines (u := u) (.inr rfl) hl hx hs (fun i ↦ z-i.val) ?_
    intro i j hij y hy h
    simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,neg_eq_iff_eq_neg] at h ⊢
    exact he.neg_pair hl hij hy h z

end Order
end Upq.Angular
