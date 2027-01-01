import Upq.Aq.ConsecutiveParts
import Upq.Aq.BlockRho

/-! # The signed row counts in a refinement by consecutive blocks -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Blocks
variable {p q m n r s : ℕ} {d : UnitaryBlockDatum p q} {e : UnitaryBlockDatum r s}
  {J : Columns}

namespace Refinement
variable {t : Fin m → Fin n} {i : Fin n} {g : Fin r → Fin m}
    (hg : StrictMono g) (hi : ∀ k, (∃ j, g j = k) ↔ t k = i)

include hg hi in
theorem fibre {R : Type} [AddCommMonoid R] (u : Fin m → R) :
    ∑ k ∈ univ with t k = i, u k = ∑ j, u (g j) := by
  symm
  refine sum_bij (fun j _ ↦ g j) (fun j _ ↦ mem_filter.mpr
      ⟨mem_univ _,(hi _).mp ⟨j,rfl⟩⟩) (fun _ _ _ _ h ↦ hg.injective h) ?_ (fun _ _ ↦ rfl)
  intro k hk
  obtain ⟨j,hj⟩ := (hi k).mpr (mem_filter.mp hk).2
  exact ⟨j,mem_univ _,hj⟩

def difference (j k : Fin m) (x : ℝ) : ℝ :=
  (if j < k then x else 0) - (if k < j then x else 0)

theorem outside {j : Fin n} (hj : j ≠ i) (ho : Antitone t) {k : Fin m} (h : t k = i)
    (u : Fin m → ℝ) :
    (∑ l ∈ univ with t l = j, difference l k (u l)) =
      difference i j (∑ l ∈ univ with t l = j, u l) := by
  rcases lt_or_gt_of_ne hj with he|he
  · simp only [difference,he.not_gt,he,if_true,if_false,zero_sub,← sum_neg_distrib]
    refine sum_congr rfl fun l hl ↦ ?_
    have e : k < l := lt_of_not_ge fun hle ↦ (not_lt_of_ge (ho hle)) (by rw [(mem_filter.mp hl).2,h]; exact he)
    simp [e,e.not_gt]
  simp only [difference,he.not_gt,he,if_true,if_false,sub_zero]
  refine sum_congr rfl fun l hl ↦ ?_
  have e : l < k := lt_of_not_ge fun hle ↦ (not_lt_of_ge (ho hle)) (by rw [(mem_filter.mp hl).2,h]; exact he)
  simp [e,e.not_gt]

include hg hi in
theorem split (ho : Antitone t) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hv : ∀ l, ∑ k ∈ univ with t k = l, u k = v l) (k : Fin r) :
    ∑ l, difference l (g k) (u l) =
      (∑ j, difference j k (u (g j))) + ∑ l, difference i l (v l) := by
  rw [← sum_fiberwise univ t]
  let b := ∑ j, difference j k (u (g j))
  change _ = b + _
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (fun _ ↦ b)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst j
    rw [fibre hg hi]
    simp only [b,difference,hg.lt_iff_lt,ite_true,lt_self_iff_false,if_false,sub_zero,add_zero]
  rw [if_neg (Ne.symm hj),zero_add,← hv,outside hj ho ((hi _).mp ⟨k,rfl⟩)]

end Refinement
end Upq.Aq.Blocks
end
