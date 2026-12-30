import Upq.TensorPermutation
import Mathlib.GroupTheory.Perm.Fin

/-! # Permutations fixing the first position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} (L : Space n)

variable {σ : Perm (Fin (d+1))}

theorem fixing_zero (hσ : σ 0 = 0) : ∃ τ : Perm (Fin d), ∀ i : Fin d, σ i.succ = (τ i).succ := by
  obtain ⟨⟨p,τ⟩,rfl⟩ := Perm.decomposeFin.symm.surjective σ
  rw [Perm.decomposeFin_symm_apply_zero] at hσ
  subst p
  exact ⟨τ,fun i ↦ by simp [Perm.decomposeFin_symm_apply_succ]⟩

theorem shuffle_tail (hσ : σ 0 = 0) {τ : Perm (Fin d)}
    (ht : ∀ i : Fin d, σ i.succ = (τ i).succ) (x : (L.power (d+1)).V) :
    L.shuffle σ x = (L.power d).tensorMap (L.power d) (L.shuffle τ) x := by
  apply L.entries_ext
  intro a
  rw [entry_shuffle,entry_next,L.entry_next a,tensor_component,entry_shuffle,
    Function.comp_apply,hσ]
  suffices Fin.tail (a ∘ σ) = (Fin.tail a) ∘ τ by rw [this]
  funext i
  exact congrArg a (ht i)

theorem shuffle_P (hσ : σ 0 = 0) (A : Order n) (z : ℝ) (x : (L.power (d+1)).V) :
    L.shuffle σ (A.P (L.power d) z x) = A.P (L.power d) z (L.shuffle σ x) := by
  obtain ⟨τ,ht⟩ := fixing_zero hσ
  rw [L.shuffle_tail hσ ht,L.shuffle_tail hσ ht]
  exact (tensor_polynomial _ (L.shuffle_equiv τ) _ _ _).symm

end Upq.Angular.Space
