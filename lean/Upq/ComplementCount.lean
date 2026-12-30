import Upq.HodgeMap

/-! # The number of orderings of the complement of a fixed label -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Space
variable {n : ℕ} (L : Space (n+1))
open scoped Classical

def completions (k : Fin (n+1)) : ℝ :=
  ∑ a : Indices n (n+1), if Function.Injective (Fin.cons k a : Indices (n+1) (n+1)) then 1 else 0

theorem cons_labels (σ : Perm (Fin (n+1))) (k : Fin (n+1)) (a : Indices n (n+1)) :
    (Fin.cons (σ k) (σ ∘ a) : Indices (n+1) (n+1)) = σ ∘ (Fin.cons k a) := by
  funext i
  cases i using Fin.cases <;> simp

theorem completions_eq (k j : Fin (n+1)) : completions k = completions j := by
  let σ := swap k j
  let e := (Equiv.refl (Fin n)).arrowCongr σ
  unfold completions
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun a _ ↦ ?_
  have h : j = σ k := (swap_apply_left k j).symm
  have he : e a = σ ∘ a := rfl
  rw [he,h,cons_labels]
  have hi : Function.Injective (σ ∘ (Fin.cons k a)) ↔
      Function.Injective (Fin.cons k a : Indices (n+1) (n+1)) :=
    ⟨fun hf _ _ e ↦ hf (congrArg σ e),fun hf ↦ σ.injective.comp hf⟩
  simp only [hi]

theorem completions_pos (n : ℕ) : 0 < completions (0 : Fin (n+1)) := by
  refine sum_pos' (fun i _ ↦ by split <;> norm_num)
    ⟨Fin.succ,mem_univ _,?_⟩
  have h : (Fin.cons 0 Fin.succ : Indices (n+1) (n+1)) = _root_.id := by
    funext i
    cases i using Fin.cases <;> simp
  rw [h,if_pos Function.injective_id]
  exact one_pos

theorem complement_unique {k j : Fin (n+1)} {a : Indices n (n+1)}
    (hk : Function.Injective (Fin.cons k a : Indices (n+1) (n+1)))
    (hj : Function.Injective (Fin.cons j a : Indices (n+1) (n+1))) : k = j := by
  obtain ⟨i,hi⟩ := (Finite.injective_iff_bijective.mp hk).2 j
  cases i using Fin.cases with
  | zero => simpa using hi
  | succ i =>
    rw [Fin.cons_succ] at hi
    exact ((Fin.succ_ne_zero i) (hj (by rw [Fin.cons_succ,Fin.cons_zero,hi]))).elim

end Upq.Angular.Space
