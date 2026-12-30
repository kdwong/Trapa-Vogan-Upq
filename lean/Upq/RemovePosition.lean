import Upq.AppendRow

/-! # The relative order of the old radial positions -/

namespace Upq.Angular
variable {n : ℕ}

def omitAt (k : Fin (n+1)) (i : Fin (n+1)) := decide (i ≠ k)

theorem old_order (k : Fin (n+1)) :
    (List.finRange (n+1)).filter (omitAt k) = (List.finRange n).map k.succAbove := by
  have hl := (List.pairwise_lt_finRange (n+1)).filter (omitAt k)
  have hr : ((List.finRange n).map k.succAbove).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp (fun h ↦ Fin.succAbove_lt_succAbove_iff.mpr h)
  apply List.Perm.eq_of_pairwise' hl hr
  apply (List.perm_ext_iff_of_nodup hl.nodup hr.nodup).mpr
  intro j
  simp only [List.mem_filter,List.mem_finRange,true_and,omitAt,decide_eq_true_eq,List.mem_map]
  exact ⟨fun h ↦ ((k.eq_self_or_eq_succAbove j).resolve_left h).imp (fun _ he ↦ he.symm),
    fun ⟨i,he⟩ ↦ he ▸ k.succAbove_ne i⟩

theorem old_after (k : Fin (n+1)) (i : Fin n) :
    (Order.after (k.succAbove i)).filter (omitAt k) = (Order.after i).map k.succAbove := by
  let f := fun j ↦ decide (k.succAbove i < j)
  have hc : (Order.after (k.succAbove i)).filter (omitAt k) =
      ((List.finRange (n+1)).filter (omitAt k)).filter f := by
    simp only [Order.after,List.filter_filter,f,Bool.and_comm]
  rw [hc,old_order,List.filter_map]
  have hf : f ∘ k.succAbove = fun j ↦ decide (i < j) := by
    funext j
    simp [f,Fin.succAbove_lt_succAbove_iff]
  rw [hf]
  rfl

theorem flatMap_omit {α : Type} (k : Fin (n+1)) (f : Fin (n+1) → List α)
    (hk : f k = []) (s : List (Fin (n+1))) :
    s.flatMap f = (s.filter (omitAt k)).flatMap f := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    by_cases h : i = k
    · subst i
      simpa only [List.filter_cons,show omitAt k k = false by simp [omitAt],
        Bool.false_eq_true,if_false,List.flatMap_cons,hk,List.nil_append] using ih
    · simp only [List.filter_cons,show omitAt k i = true by simp [omitAt,h],ite_true,
        List.flatMap_cons,ih]

end Upq.Angular
