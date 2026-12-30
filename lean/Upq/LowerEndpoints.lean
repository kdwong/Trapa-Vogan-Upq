import Upq.CrossingWeights
import Upq.EndpointExterior

/-! # The inequalities at the two ends of the marked row -/

noncomputable section
namespace Upq.Angular
open Opposition
variable {n a b : ℕ} {A : Order n} {x : Row} {S : Sides n a b} {D R : Rows}

def Order.offset (A : Order n) (c : ℤ) (i : Fin n) : ℝ :=
  1 + ((c:ℝ) - A.γ i)/2

def Order.distance (A : Order n) (c : ℤ) (i : Fin n) : ℝ :=
  1 + ((c - A.γ i).natAbs : ℝ)/2

theorem Order.distance_eq (x : Row) (A : Order n) (j m : Fin (n+1)) (i) :
    A.distance x.γ i =
      1+(Space.diff (A.adjoinAt x j m).γ j (j.succAbove i):ℝ)/2 := by
  simp only [distance,Space.diff,γ,adjoin_new,adjoin_old]

theorem Order.distance_ge (A : Order n) (c : ℤ) (i) : 1 ≤ A.distance c i := by
  unfold distance
  exact le_add_of_nonneg_right (by positivity)

theorem Order.distance_abs (A : Order n) (c : ℤ) (i) :
    A.distance c i = 1 + |(c:ℝ) - A.γ i|/2 := by
  rw [distance,← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]

theorem Sides.left_distance (hc : A.CutAt x.γ S.mark) (i) :
    A.distance x.γ (S.left i) = (S.L A).offset (-x.γ) i := by
  rw [Order.distance_abs,abs_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr (left_angle hc i))),
    Order.offset,Lγ,Int.cast_neg,Int.cast_neg]
  ring

theorem Sides.right_distance (hc : A.CutAt x.γ S.mark) (k) :
    A.distance x.γ (S.right k) = (S.R A).offset x.γ k := by
  rw [Order.distance_abs,abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (right_angle hc k).le))]
  rfl

namespace Opposition.LowerCut
variable (h : LowerCut A x D R)
include h

theorem minimum {y : Row} (hy : y ∈ D+R) : x.v ≤ y.v := by
  have e := h.extreme.1 _ (dual_mem.mpr hy)
  simpa only [Row.dual,neg_le_neg_iff] using e

theorem strict {y : Row} (hy : y ∈ R) : x.v+1 ≤ y.v := by
  have hy' := Multiset.mem_add.mpr (Or.inr (a := y ∈ D) hy)
  have e := h.minimum hy'
  have f := h.extreme.2 _ (dual_mem.mpr hy')
  have g := h.right y hy
  rw [Row.dual_γ,Row.dual_γ,neg_le_neg_iff] at f
  change -y.v = -x.v → x.γ ≤ y.γ at f
  unfold Row.γ at *
  omega

theorem radius (hc : A.CutAt x.γ S.mark) (k : Fin b) : 1 ≤ x.radius := by
  let y := A.row (S.right k)
  have hy : y.γ < x.γ := Sides.right_angle hc k
  have hm' : x.v+1 ≤ y.v := by
    rcases Multiset.mem_add.mp (Order.row_mem h.present (S.right k)) with hd|hr
    · exact False.elim (hy.not_ge (h.left _ hd))
    · exact h.strict hr
  have e := y.valid
  have hx : 2 ≤ x.diameter := by unfold Row.diameter; unfold Row.γ at hy; omega
  unfold Row.radius
  linarith [show (2:ℝ) ≤ x.diameter by exact_mod_cast hx]

theorem regular (i : Fin n) : 0 < x.radius - A.ν i + A.distance x.γ i := by
  have hy : (x.v:ℝ) ≤ (A.row i).v := Int.cast_le.mpr (h.minimum (Order.row_mem h.present i))
  rw [Order.distance_abs]
  have e := neg_le_abs ((x.γ:ℝ) - A.γ i)
  unfold Order.ν Order.γ Row.radius Row.diameter Row.γ at *
  push_cast at *
  linarith

theorem right_poly (hr : (S.R A).Presents R) {N : Space b}
    (hn : N.Rational) (hp : (S.R A).Nonnegative N.defining) :
    (S.R A).PolyNonnegative N (x.v+1) := by
  apply Order.positive_from_left hr hn hp
  intro z hz
  by_contra hf
  obtain ⟨y,hy,he⟩ := Order.endpoint_of_singular hr hn hf
  have ha : (x.v:ℝ)+1 ≤ y.v := by exact_mod_cast h.strict hy
  exact hz.not_ge (he.elim (fun e ↦ e.symm ▸ ha.trans (Int.cast_le.mpr y.valid))
    (fun e ↦ e.symm ▸ ha))

end Opposition.LowerCut
end Upq.Angular
