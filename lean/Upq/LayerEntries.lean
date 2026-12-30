import Upq.LayerTensor

/-! # Coordinates of tensors supported on the old labels -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}

theorem labels_cases (a : Indices d (n+1)) :
    (∃ j : Indices d n, a = Fin.succ ∘ j) ∨ ∃ i, a i = 0 := by
  by_cases h : ∃ i, a i = 0
  · exact Or.inr h
  push Not at h
  choose j hj using fun i ↦ Fin.exists_succ_eq_of_ne_zero (h i)
  exact Or.inl ⟨j,funext fun i ↦ (hj i).symm⟩

namespace LayerMap
variable (F : LayerMap L M b)

theorem expand_old (a : Indices d n) (x : (L.power d).V) :
    M.entry (Fin.succ ∘ a) ((F.expand d).f x) = F.f (L.entry a x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [M.entry_next,expand_next,Function.comp_apply,into_old,L.entry_next]
    exact ih (Fin.tail a) _

theorem expand_zero (a : Indices d (n+1)) (x : (L.power d).V) (i : Fin d) (hi : a i = 0) :
    M.entry a ((F.expand d).f x) = 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [M.entry_next,expand_next]
    by_cases he : a 0 = 0
    · rw [he,into_zero,map_zero]
    obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero he
    rw [← hj,into_old]
    induction i using Fin.cases with
    | zero => contradiction
    | succ i => exact ih _ _ i hi

theorem column_old (a : Indices d n) (x : (L.power (d+1)).V) :
    M.column (Fin.succ ∘ a) ((F.expand (d+1)).f x) = F.into (L.column a x) := by
  apply M.bundle_ext
  intro i
  rw [M.column_apply,M.entry_cons,expand_next]
  induction i using Fin.cases
  · rw [into_zero,into_zero,map_zero]
  · rw [into_old,into_old,expand_old,L.column_apply,L.entry_cons]

theorem column_zero (a : Indices d (n+1)) (x : (L.power (d+1)).V) (i : Fin d) (hi : a i = 0) :
    M.column a ((F.expand (d+1)).f x) = 0 := by
  apply M.bundle_ext
  intro k
  rw [M.column_apply,map_zero]
  exact F.expand_zero _ _ i.succ (by rw [Fin.cons_succ,hi])

end LayerMap
end Upq.Angular.Space
