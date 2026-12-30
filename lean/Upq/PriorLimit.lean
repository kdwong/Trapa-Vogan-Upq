import Upq.BlockTerms

/-! # The contributions of the preceding blocks in Lemma 7.2 -/

noncomputable section
open Filter Topology
namespace Upq.Angular
open Finset
variable {n : ℕ} {A : Order n} {D : Rows} {γ : Weight n} {i j : Fin n}
namespace Order
variable {z : ℝ} {p : Fin n → ℝ}
variable {s : ℤ} {r : ℕ → ℝ} {P : Prop}
    (ha : Antitone A.γ) (hb : A.Above s)
    (hp : ∀ i j, i < j → A.γ i = A.γ j → p i = p j)
    (hr : Tendsto r atTop (𝓝 0)) (hn : ∀ k, 0 < r k) (hu : ∀ k, r k < 1)
include ha hb hp hr hn hu

theorem prior_limit (j : Fin n)
    (hi : ∀ i < j, BlockEnd A.γ i → CountBound P (A.initial i) s) :
    FiniteLimit P (fun k ↦ r k * A.prior p j (s+r k)) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    induction j using Fin.induction with
    | zero =>
      have h := hr.mul (coefficient_limit hb hr p 0).neg
      rw [zero_mul] at h
      exact (FiniteLimit.vanishing P h).congr (fun k ↦ by
        rw [prior_zero (offset_off _ (hn k) (hu k)) (hb.add (hn k))])
    | succ i ih =>
      have hi' := ih (fun j hj ↦ hi j (hj.trans Fin.castSucc_lt_succ))
      have hm : FiniteLimit P (fun k ↦
          r k * ratio (A.initial i.castSucc) (s+r k) *
            (A.coefficient p i.castSucc (s+r k) - A.coefficient p i.succ (s+r k))) := by
        by_cases he : A.γ i.castSucc = A.γ i.succ
        · exact (FiniteLimit.zero P).congr (fun k ↦ by
            simp only [coefficient,he,hp _ _ Fin.castSucc_lt_succ he,sub_self,mul_zero])
        · have hh := hi i.castSucc Fin.castSucc_lt_succ
            (next_end ha (i := i.castSucc) (j := i.succ) rfl he)
          exact ((ratio_limit hr (fun k ↦ (hn k).ne') _ _).mpr hh).mul
            ((coefficient_limit hb hr p _).sub (coefficient_limit hb hr p _))
      exact (hi'.add hm).congr (fun k ↦ by
        rw [prior_step (offset_off _ (hn k) (hu k)) (hb.add (hn k)),mul_add,mul_assoc])

end Order
end Upq.Angular
