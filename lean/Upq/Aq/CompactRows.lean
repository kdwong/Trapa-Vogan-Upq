import Upq.Aq.RootTotals
import Mathlib.Order.Preorder.Finite
import Mathlib.GroupTheory.Perm.Basic

/-! # The compact dot action -/

namespace Upq.Aq
namespace Row

def Decreasing (x : Row) := x.Pairwise (· ≥ ·)
def Bound (x : Row) (b : ℤ) := ∀ z ∈ x, -b ≤ z ∧ z ≤ b

variable {x y : Row} {b c : ℤ}

theorem bound (x : Row) : ∃ b, 0 ≤ b ∧ Bound x b := by
  induction x with
  | nil => exact ⟨0,le_rfl,by simp [Bound]⟩
  | cons a x ih =>
    obtain ⟨b,hb,hx⟩ := ih
    refine ⟨max b |a|,le_max_of_le_left hb,fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · have := le_abs_self z
      have := neg_le_abs z
      omega
    · have := hx z hz
      omega

theorem Bound.mono (h : Bound x b) (he : b ≤ c) : Bound x c := by
  intro z hz
  have := h z hz
  omega

theorem Bound.sum (h : Bound x b) :
    -(x.length * b) ≤ x.sum ∧ x.sum ≤ x.length * b := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have ha := h a (by simp)
    have ht := ih fun z hz ↦ h z (by simp [hz])
    simp only [List.sum_cons,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,
      add_mul,one_mul]
    omega

theorem Bound.part (h : Bound x b) (hb : 0 ≤ b) (i n : ℕ) :
    -((n : ℤ) * b) ≤ ((x.drop i).take n).sum ∧ ((x.drop i).take n).sum ≤ (n : ℤ) * b := by
  have hs : Bound ((x.drop i).take n) b :=
    fun z hz ↦ h z (List.drop_subset _ _ (List.take_subset _ _ hz))
  have hl : ((((x.drop i).take n).length : ℤ)) ≤ n := by simp
  have := mul_le_mul_of_nonneg_right hl hb
  have := hs.sum
  omega

/-- ζ = σ(ξ + ρ) − ρ in a compact row. The argument i is a
destination and σ i is the source of its shifted entry. -/
def Dot (x y : Row) (σ : Equiv.Perm (Fin x.length)) : Prop :=
  x.length = y.length ∧ ∀ (i : Fin x.length) (hi : i.val < y.length),
    y[i.val] = x[(σ i).val] + i.val - (σ i).val

theorem Dot.bound {σ : Equiv.Perm (Fin x.length)} (h : Dot x y σ) (hx : Bound x b) :
    Bound y (b + x.length) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
  have hj : i < x.length := hi.trans_eq h.1.symm
  let a := σ ⟨i,hj⟩
  have he : y[i] = x[a.val] + i - a.val := h.2 ⟨i,hj⟩ hi
  have h₀ := hx _ (List.getElem_mem a.isLt)
  omega

theorem Dot.refl (x : Row) : Dot x x (Equiv.refl _) := by
  exact ⟨rfl,fun i _ ↦ by simp⟩

theorem Dot.unique {σ : Equiv.Perm (Fin x.length)} (h : Dot x y σ) (hs : σ = 1) :
    y = x := by
  subst σ
  apply List.ext_getElem h.1.symm
  intro i hi hi'
  simpa using h.2 ⟨i,hi'⟩ hi

theorem Dot.ordered {σ : Equiv.Perm (Fin x.length)} (h : Dot x y σ) (hx : Decreasing x)
    {i j : Fin x.length} (hij : i < j) (hi : i.val < y.length) (hj : j.val < y.length)
    (hy : y[j.val] ≤ y[i.val]) : σ i < σ j := by
  by_contra! hk
  have he : x[(σ i).val] ≤ x[(σ j).val] := by
    rcases hk.eq_or_lt with he|he
    · exact (hij.ne (σ.injective he.symm)).elim
    · exact List.pairwise_iff_getElem.mp hx _ _ _ _ he
  rw [h.2 i hi,h.2 j hj] at hy
  omega

theorem Dot.dominant {σ : Equiv.Perm (Fin x.length)} (h : Dot x y σ) (hx : Decreasing x)
    (hy : Decreasing y) : σ = 1 := by
  have hs : StrictMono σ := by
    intro i j hij
    exact h.ordered hx hij (i.isLt.trans_eq h.1) (j.isLt.trans_eq h.1)
      (List.pairwise_iff_getElem.mp hy _ _ _ _ hij)
  exact Equiv.ext fun i ↦ congrFun hs.eq_id i

end Row
end Upq.Aq
