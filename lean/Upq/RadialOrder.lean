import Upq.OppositionWord
import Mathlib.Data.Fin.SuccPred

/-! # Inserting one label in an ordered list of radii -/

noncomputable section
namespace Upq.Angular
open Finset
variable {n : ℕ}

theorem insertion_point {f : Fin n → ℝ} (hf : Antitone f) (t : ℝ) :
    ∃ k : Fin (n+1), ∀ i : Fin n,
      (k.succAbove i < k → t ≤ f i) ∧ (k < k.succAbove i → f i ≤ t) := by
  classical
  let S := univ.filter fun k : Fin (n+1) ↦ ∀ i : Fin n, k = i.castSucc → f i ≤ t
  have hne : S.Nonempty := by
    refine ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i h
    exact False.elim ((Fin.castSucc_lt_last i).ne' h)
  let k := S.min' hne
  refine ⟨k,?_⟩
  intro i
  constructor
  · intro h
    by_contra! hl
    have hm : i.castSucc ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j hj
      exact (Fin.castSucc_injective _ hj) ▸ hl.le
    exact ((Fin.succAbove_lt_iff_castSucc_lt k i).mp h).not_ge (S.min'_le _ hm)
  · intro h
    have hi := (Fin.lt_succAbove_iff_le_castSucc k i).mp h
    have hk : ∀ j : Fin n, k = j.castSucc → f j ≤ t :=
      (mem_filter.mp (S.min'_mem hne)).2
    suffices ∀ a : Fin (n+1), a ≤ i.castSucc → (∀ j : Fin n, a = j.castSucc → f j ≤ t) →
        f i ≤ t from this k hi hk
    intro a
    induction a using Fin.lastCases with
    | last => exact fun ha ↦ False.elim ((Fin.castSucc_lt_last i).not_ge ha)
    | cast j =>
      intro hji hle
      exact (hf (Fin.castSucc_le_castSucc_iff.mp hji)).trans (hle j rfl)

def insertPerm (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  let f : Fin (n+1) → Fin (n+1) := Fin.insertNth k (Fin.last n) (fun j ↦ (σ j).castSucc)
  Equiv.ofBijective f (by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩
    intro i j
    rcases k.eq_self_or_eq_succAbove i with ei|⟨i,ei⟩ <;>
      rcases k.eq_self_or_eq_succAbove j with he|⟨j,he⟩ <;>
      simp [f,ei,he]
    exact (Fin.castSucc_lt_last _).ne')

theorem insertPerm_new (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) :
    insertPerm σ k k = Fin.last n := by simp [insertPerm]

theorem insertPerm_old (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) (i : Fin n) :
    insertPerm σ k (k.succAbove i) = (σ i).castSucc := by simp [insertPerm]

theorem insertPerm_old_symm (σ : Equiv.Perm (Fin n)) (k : Fin (n+1)) (i : Fin n) :
    (insertPerm σ k).symm i.castSucc = k.succAbove (σ.symm i) := by
  apply (insertPerm σ k).injective
  rw [Equiv.apply_symm_apply,insertPerm_old,Equiv.apply_symm_apply]

end Upq.Angular
