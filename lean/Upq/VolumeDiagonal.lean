import Upq.IndexSum
import Upq.InitialBlock

/-! # The shift in the parameter cancels the transposition terms -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {L : Space (n+1)} {u v : Weight (n+1)} {A : Order (n+1)}
namespace Order
variable {D : Rows} {i j : Fin (n+1)} {x : (L.power (n+1)).V}

theorem diagonal_swap (h : A.earlier j (A.σ i))
    (hx : ∀ k < i, L.shuffle (swap i k) x = -x) :
    (∑ k, if j = A.σ k then L.entry (A.σ ∘ swap i k) x else 0) = -L.entry A.σ x := by
  have he : A.σ.symm j < i := by simpa only [earlier,symm_apply_apply] using h
  rw [sum_eq_single (A.σ.symm j)]
  · rw [if_pos (A.σ.apply_symm_apply j).symm,← entry_shuffle,hx _ he,map_neg]
  · intro k _ hk
    exact if_neg (fun hj ↦ hk ((A.σ.symm_apply_eq.mpr hj).symm))
  · simp

theorem diagonal_line (h : A.AboveSum L (d := n+1) (A.indexSum A.σ) x)
    (hx : ∀ k < i, L.shuffle (swap i k) x = -x) (u : Weight (n+1)) (z : ℝ) :
    L.entry A.σ (A.line L u i (z-i.val) x) =
      ((z:ℂ) - u (A.σ i)) • L.entry A.σ x := by
  rw [line_entry]
  have he (j) (hj : j ∈ univ.filter (fun k ↦ A.earlier k (A.σ i))) :
      L.E j (A.σ i) (L.entry (Function.update (A.σ : Indices (n+1) (n+1)) i j) x) +
        (∑ k, if j = A.σ k then L.entry (A.σ ∘ swap i k) x else 0) = -L.entry A.σ x := by
    have hj' := (mem_filter.mp hj).2
    rw [h _ (A.indexSum_lt hj'),map_zero,zero_add,diagonal_swap hj' hx]
  rw [sum_congr rfl he,sum_const,card_before,symm_apply_apply,
    ← Nat.cast_smul_eq_nsmul ℂ,Complex.ofReal_sub,Complex.ofReal_natCast]
  module

end Order
end Upq.Angular
