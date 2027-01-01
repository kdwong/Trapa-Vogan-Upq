import Upq.ExchangeAxes
import Mathlib.Order.Preorder.Finite

/-! # Any two decreasing orders differ by adjacent exchanges at equal values -/

noncomputable section
open Equiv Finset
namespace Upq.Angular.Transposition
variable {n : ℕ} {σ τ : Perm (Fin n)} {i j : Fin n}

private def score (τ σ : Perm (Fin n)) : ℤ :=
  ∑ i : Fin n, (i.val:ℤ) * (τ.symm (σ i)).val

private theorem improves (ha : i.val+1 = j.val) (h : τ.symm (σ j) < τ.symm (σ i)) :
    score τ σ < score τ (σ * swap i j) := by
  have hn : i ≠ j := by omega
  let c := fun k ↦ ((τ.symm (σ k)).val : ℤ)
  have e (k : Fin n) :
      (k.val:ℤ) * (τ.symm ((σ * swap i j) k)).val - (k.val:ℤ) * (τ.symm (σ k)).val =
        (if k = i then (i.val:ℤ) * (c j - c i) else 0) +
        (if k = j then (j.val:ℤ) * (c i - c j) else 0) := by
    by_cases hi : k = i
    · simp [hi,hn,c,mul_sub]
    by_cases hj : k = j
    · simp [hj,Ne.symm hn,c,mul_sub]
    simp [hi,hj,swap_apply_of_ne_of_ne]
  rw [← sub_pos,score,score,← sum_sub_distrib]
  simp_rw [e]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_univ _),if_pos (mem_univ _),← ha]
  push_cast
  have hh : c j < c i := by unfold c; exact_mod_cast h
  linarith

private theorem sorted_of_adjacent {ρ : Perm (Fin n)}
    (h : ∀ i j : Fin n, i.val+1 = j.val → ρ i ≤ ρ j) : StrictMono ρ := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    exact fun i ↦ lt_of_le_of_ne (h _ _ rfl) (ρ.injective.ne (by simp [Fin.ext_iff]))

theorem ties_induction {ν : Fin n → ℝ} {P : Perm (Fin n) → Prop}
    (hσ : Antitone (ν ∘ σ)) (hτ : Antitone (ν ∘ τ)) (hs : P σ)
    (h : ∀ ρ, P ρ → ∀ i j : Fin n, i.val+1 = j.val → ν (ρ i) = ν (ρ j) →
      P (ρ * swap i j)) : P τ := by
  classical
  let S := univ.filter (fun ρ : Perm (Fin n) ↦ P ρ ∧ Antitone (ν ∘ ρ))
  obtain ⟨ρ,hρ,hmax⟩ := exists_max_image S (score τ) ⟨σ,mem_filter.mpr ⟨mem_univ _,hs,hσ⟩⟩
  obtain ⟨hp,ha⟩ := (mem_filter.mp hρ).2
  have hm : StrictMono (τ.symm * ρ) := by
    apply sorted_of_adjacent
    intro i j hij
    by_contra! he
    have hv : ν (ρ i) = ν (ρ j) := le_antisymm
      (by simpa using hτ he.le) (ha (by omega : i ≤ j))
    have eq : ν ∘ (ρ * swap i j) = ν ∘ ρ := by
      funext k
      by_cases hi : k = i
      · simp [hi,hv]
      by_cases hj : k = j
      · simp [hj,hv]
      simp [swap_apply_of_ne_of_ne hi hj]
    exact (improves hij he).not_ge (hmax _ (mem_filter.mpr
      ⟨mem_univ _,h _ hp i j hij hv,eq.symm ▸ ha⟩))
  have he : ρ = τ := by
    apply Equiv.ext
    intro k
    exact τ.symm_apply_eq.mp (congrFun hm.eq_id k)
  exact he ▸ hp

end Upq.Angular.Transposition
end
