import Upq.ReducedPositive
import Upq.Rectangular

/-! # Elimination for the mixed product on the remaining coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {m n g : ℕ} {A C : Order m} {B : Order n} {L M : Space m}
variable {u v : Weight m} {a b : ℤ} {D : Rows}
namespace FrontSplit
variable (S : FrontSplit C B g) (M)
variable {q : (S.oldDual M).Bundle} {x : M.paired.V}
variable {M} (hm : M.Rational)
include hm

theorem coupled_shift (hb : B.Presents D) (hp : Opposition.positive D)
    {z h α c s : ℝ} (hP : B.PolyNonnegative (S.oldDual M) z) (hh : (n:ℝ) < h)
    (hac : 0 ≤ α*c) (hs : 0 < s)
    {p : (S.headDual M).Bundle} (ht : S.tailIndex M q)
    (hq : q ∈ (S.oldDual M).defining.weight B.γ)
    (h₁ : S.F M.contragredient ((α:ℂ) • ((c:ℂ) • p -
      S.reducedR M (M.subCoupling S.old h q)) + (s:ℂ) • p) = 0)
    (h₂ : B.H (S.oldDual M).defining (B.P (S.oldDual M) z (M.subCoupling S.old h q) -
      S.T M.contragredient ((c:ℂ) • p - S.reducedR M (M.subCoupling S.old h q)) +
      (s:ℂ) • q) = 0) :
    S.F M.contragredient p = 0 ∧ B.H (S.oldDual M).defining q = 0 := by
  let W := M.subCoupling S.old h
  have hn := (hm.contragredient.subrank S.inj_old).defining
  have he := subCoupling_bound S.inj_old hm hb hp hq h
  have hw := subCoupling_weight S.inj_old hm hq h
  have hl := S.reduced_positive hm hb hp (S.tail_couple ht h) hw
  have h₀ := (mul_nonneg (sub_nonneg.mpr hh.le) (hp B hb _ hn _ hq)).trans he
  have hel := Hermitian.rectangle_eliminate (R := S.reducedR M ∘ₗ W)
    (P := B.P (S.oldDual M) z ∘ₗ W) (q := q) (S.HT hm.contragredient) h₁ h₂
  have hz := Hermitian.rectangle_pair (R := S.reducedR M ∘ₗ W)
    (P := B.P (S.oldDual M) z ∘ₗ W) (q := q) (y := W q)
    hac hs (hP _ hw) h₀ hl hel
  have hq₀ := (hp B hb _ hn).null hb hn hq
    (le_antisymm (nonpos_of_mul_nonpos_right (he.trans_eq hz) (sub_pos.mpr hh)) (hp B hb _ hn _ hq))
  refine ⟨Hermitian.rectangle_first (R := S.reducedR M) hac hs h₁ ?_,hq₀⟩
  rw [S.F_reduced hm,subCoupling_H S.inj_old hm,hq₀,map_zero,map_zero]

end FrontSplit
end Upq.Angular.Order
