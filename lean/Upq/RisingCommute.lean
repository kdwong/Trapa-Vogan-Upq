import Upq.CorrectedProduct
import Upq.RisingSymmetry

/-! # The linear products commute on the symmetric weight space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {u v η : Weight n} {A : Order n}
namespace Order
variable {D : Rows} {i j : Fin (d+1)} {x : (L.power (d+1)).V}

theorem corrected_ordered (A : Order n) (u : Weight n) (z : ℝ) {l : List (Fin (d+1))}
    (ho : l.Pairwise (· < ·)) (hs : L.Signed (d := d+1) 1 x) :
    A.correctedList L u z l x = A.sublines L u (fun i ↦ z+i.val) l x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.pairwise_cons] at ho
    rw [corrected_cons,sublines_apply,ih ho.2,corrected_apply,line_linear]
    let y := A.sublines L u (fun i ↦ z+i.val) l x
    have h (k : Fin (d+1)) (hk : k ∈ Iio i) : L.shuffle (swap k i) y = y := by
      have hki := mem_Iio.mp hk
      have hk' : k ∉ l := fun h ↦ hki.asymm (ho.1 k h)
      have hi' : i ∉ l := fun h ↦ (lt_irrefl _) (ho.1 i h)
      unfold y
      rw [A.sublines_swap L u hk' hi']
      exact congrArg (A.sublines L u _ l) (by simpa using hs k i hki.ne)
    rw [sum_congr rfl h,sum_const,Fin.card_Iio,Complex.ofReal_natCast,Nat.cast_smul_eq_nsmul]

theorem corrected_symmetric (A : Order n) (u : Weight n) (z : ℝ)
    (hs : L.Signed (d := d+1) 1 x) :
    A.correctedList L u z (List.finRange (d+1)) x = A.rising L u z (d+1) x := by
  rw [A.corrected_ordered _ _ (List.pairwise_lt_finRange _) hs,
    rising,lines,List.ofFn_eq_map]
  rfl

theorem LinearExchange.commute (he : A.LinearExchange u) (hl : L.Rational)
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
    (hs : L.Signed (d := d) 1 x) (z w : ℝ) :
    A.rising L u z d (A.rising L u w d x) = A.rising L u w d (A.rising L u z d x) := by
  cases d with
  | zero => rfl
  | succ d =>
    have h := he.commute_lists hl hx z w (List.finRange _) (List.finRange _)
    rw [A.corrected_symmetric u w hs,A.corrected_symmetric u z hs,
      A.corrected_symmetric u z (he.symmetric hl hx hs w),
      A.corrected_symmetric u w (he.symmetric hl hx hs z)] at h
    exact h

end Order
end Upq.Angular
