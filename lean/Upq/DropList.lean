import Upq.DropChoices

/-! # A single endpoint move on lists, allowing repeated rows -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {B C : Order (n+1)} {D : Rows}
variable {x y : Row} {i j k : Fin (n+1)} {r s b : ℤ}
namespace Order

theorem CutAt.movable (ha : A.Presents D) (h : A.CutAt (r+s) j)
    (hc : C.row = (A.adjoinAt (pair r s) j 0).row)
    (h₁ : ∀ x ∈ D, r+s ≤ x.γ → s-1 ≠ x.u ∧ s-1 ≠ x.v)
    (h₂ : ∀ x ∈ D, x.γ < r+s → s ≠ x.u ∧ s ≠ x.v) : C.Movable j s := by
  have hm (i) : A.row i ∈ D := ha.1 ▸ A.mem_rows i
  constructor
  · simp only [Touches,upperEnd,lowerEnd,hc,adjoin_new,pair]; omega
  · intro i hi
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi.ne
    rw [Touches,upperEnd,lowerEnd,hc,adjoin_old,not_or]
    exact h₁ _ (hm l) ((h l).1 hi)
  · intro i hi
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi.ne'
    rw [Touches,upperEnd,lowerEnd,hc,adjoin_old,not_or]
    exact h₂ _ (hm l) ((h l).2 hi)

end Order

namespace Opposition

theorem drop_list (hp : positive (pair r s ::ₘ D))
    (hb : polynomial (dual (pair r s ::ₘ D)) (-s))
    (h₁ : ∀ x ∈ D, r+s ≤ x.γ → s-1 ≠ x.u ∧ s-1 ≠ x.v)
    (h₂ : ∀ x ∈ D, x.γ < r+s → s ≠ x.u ∧ s ≠ x.v) :
    positive (pair r (s-1) ::ₘ D) := by
  intro m B hB M hm
  cases m with
  | zero =>
    have he := congrArg Multiset.card hB.1
    simp [Order.rows] at he
  | succ m =>
    obtain ⟨A,i,k,ha,rfl⟩ := Order.mark hB
    obtain ⟨j,hj⟩ := Order.cut_exists ha.2.1 (r+s)
    obtain ⟨hc,π,hπ⟩ := hj.after ha (by rw [pair_γ]; omega) hB
    have hj' : A.CutAt (pair r s).γ j := by rwa [pair_γ]
    obtain ⟨C,hc',he⟩ := hj'.original ha
    have hs := hj.movable ha he h₁ h₂
    have hR (l : Fin (m+1)) (hl : l ≠ j) :
        C.row l = (A.adjoinAt (pair r (s-1)) j k).row l := by
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hl
      rw [he,Order.adjoin_old,Order.adjoin_old]
    obtain ⟨S,hS⟩ := Order.drop_exists hc' hc (by rw [he,Order.adjoin_new])
      (Order.adjoin_new _ _ _ _) hR hs
    exact hπ.nonnegative hm (S.nonnegative_after hc' hc
      (by rw [hS]; exact Order.adjugate_positive hc' hp hb) hm)

end Opposition
end Upq.Angular
