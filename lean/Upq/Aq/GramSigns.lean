import Upq.Aq.ListAction
import Upq.TraceResolution

/-! # The two action forms in exterior degree one -/

noncomputable section
open ClassicalFPP LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq
open Angular
variable {p q : ℕ} {A : Order q} {T : Rows} {C F : Coeff q} {L : Space q}
  {r : ℤ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}


namespace Coeff

def Nonnegative (C : Coeff q) (H : Sesqui C.V) (P : Fin q → Fin q → Module.End ℂ C.V) :=
  ∀ x : Fin q → C.V, 0 ≤ (∑ i, H (x i) (∑ j, P i j (x j))).re

theorem trace_nonnegative {H : Sesqui C.V} {P : Fin q → Fin q → Module.End ℂ C.V}
    (h : C.Nonnegative H P) (S R : L.Bundle →ₗ[ℂ] C.V)
    (he : ∀ i v, R (L.insertAt i v) = ∑ j, P i j (S (L.insertAt j v))) :
    0 ≤ (tracePair L.defining H S R).re := by
  rw [trace_tensor]
  simp only [tracePair_apply,Space.columns,comp_apply,he]
  rw [sum_comm,Complex.re_sum]
  exact sum_nonneg fun i _ ↦ h _

theorem gram {V : Type} [AddCommGroup V] [Module ℂ V] (K : Sesqui V)
    (hp : ∀ x ≠ 0, 0 < (K x x).re)
    {H : Sesqui C.V} {P : Fin q → Fin q → Module.End ℂ C.V}
    (R : Fin p → Fin q → C.V → V) (a : ℝ) (ha : 0 ≤ a)
    (he : ∀ i j x y, H x (P i j y) = (a:ℂ) * ∑ k, K (R k i x) (R k j y)) :
    C.Nonnegative H P := by
  intro x
  simp only [map_sum,he,← mul_sum,Complex.re_ofReal_mul]
  refine mul_nonneg ha ?_
  rw [show (∑ i, ∑ j, ∑ k, K (R k i (x i)) (R k j (x j))) =
      ∑ k, K (∑ i, R k i (x i)) (∑ j, R k j (x j)) by
        simp only [map_sum,LinearMap.sum_apply]
        rw [sum_comm, sum_comm (s := (univ : Finset (Fin p)))]
        exact sum_congr rfl fun _ _ ↦ sum_comm,Complex.re_sum]
  refine sum_nonneg fun k _ ↦ ?_
  by_cases h : ∑ i, R k i (x i) = 0
  · simp [h]
  exact (hp _ h).le

end Coeff

section
variable (G : UnitaryPair p q) (X : Representations.{0} G.pair)

theorem W_opposite (i j : Fin q) (v : (W G X).V) :
    ((W G X).P (offset p q-p) j i v).val =
    -∑ k, G.units X (.inl k) (.inr i) (G.units X (.inr j) (.inl k) v.val) := by
  have he (k : Fin p) : G.units X (.inl k) (.inr i) (G.units X (.inr j) (.inl k) v.val) =
      G.units X (.inr j) (.inl k) (G.units X (.inl k) (.inr i) v.val) -
      G.units X (.inr j) (.inr i) v.val := by
    rw [commutator_eq (unit_bracket (G.matrix_units X) _ _ _ _)]
    by_cases h : i = j <;> simp [h,sub_eq_add_neg]
    exact v.property k k
  rw [W_formula]
  change (if j = i then _ else (0:ℂ)) • v.val + _ • Axes.D (G.units X) j i v.val -
    CB (G.units X) j i v.val = _
  simp only [he,sub_sub_cancel,Complex.ofReal_natCast,sub_self,mul_zero,ite_self,
    zero_smul,zero_add,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    CB,LinearMap.sum_apply,Module.End.mul_apply,Axes.D,neg_sub,Nat.cast_smul_eq_nsmul]

end

end Upq.Aq
