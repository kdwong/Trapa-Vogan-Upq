import Upq.FirstLabel

/-! # The unit displacement of the upper triangular diagonal -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable (h : A.Starts j)
include h

theorem Starts.insert_up (v : Weight n) (z : ℝ) (x : L.Bundle) :
    A.up L.defining v z (L.defining.insertAt j x) =
      ((z:ℂ)-v j) • L.defining.insertAt j x := by
  apply L.defining.bundle_ext
  intro i
  have he (k) (hk : A.earlier i k) : L.defining.component k (L.defining.insertAt j x) = 0 := by
    rw [insert_apply,if_neg (by rintro rfl; exact h.none i hk)]
  rw [up_apply,map_smul,sum_eq_zero,sub_zero,insert_apply]
  · split
    · subst i; rfl
    · rw [smul_zero,smul_zero]
  · intro k _
    split
    · rename_i hk; rw [he k hk,map_zero]
    · rfl

theorem Starts.remaining_sum (x : L.Bundle) :
    (∑ k with A.earlier j k, L.insertAt k (L.component k x)) + L.insertAt j (L.component j x) = x := by
  have he : univ.filter (A.earlier j) = univ.erase j := by
    ext k; simp [h.before]
  rw [he,Finset.sum_erase_add _ _ (mem_univ j),L.decompose]

theorem Starts.inner_up (v : Weight n) (z : ℝ) (x : L.Bundle) :
    A.up L.defining v z (L.innerInsert j x) + L.defining.insertAt j x =
      L.innerInsert j (A.up L (v-box j) z x) := by
  apply L.defining.bundle_ext
  intro i
  rw [map_add,up_apply,innerInsert_entry,L.defining.insert_apply,innerInsert_entry,
    up_apply,map_sub,map_smul,← sum_filter,← sum_filter,map_sum]
  have ht (k) (_hk : k ∈ univ.filter (A.earlier i)) :
      L.defining.E k i (L.defining.component k (L.innerInsert j x)) =
      L.insertAt j (L.E k i (L.component k x)) +
        (if i = j then L.insertAt k (L.component k x) else 0) := by
    rw [innerInsert_entry,insert_action]
  rw [sum_congr rfl ht,sum_add_distrib]
  simp only [Pi.sub_apply,box,Int.cast_sub]
  by_cases he : i = j
  · subst i
    simp only [if_true,Int.cast_one]
    have hh := h.remaining_sum x
    rw [eq_sub_of_add_eq hh]
    module
  · simp [he,Ne.symm he]

end Order
end Upq.Angular
