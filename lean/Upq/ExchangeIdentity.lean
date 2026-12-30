import Upq.PolynomialBracket

/-! # Equation (34) on upper invariants

The (i,k),(j,l) matrix entry of the identity contains the transposed
pair of output indices on the left and of input indices on the right. -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}

theorem quad_apply (s : ℝ) (i j : Fin n) (v : V) :
    quad E s i j v = (if i = j then ((s : ℂ) * (s - p)) • v else 0) +
      (s : ℂ) • Axes.D E i j v - CB E i j v := by
  unfold quad
  split <;> rfl

set_option maxHeartbeats 600000 in
theorem quad_exchange (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (s t : ℝ) (i j k l : Fin n) :
    ((t : ℂ) - s) • commutator (quad E s i j) (quad E t k l) v =
      quad E t k j (quad E s i l v) - quad E s k j (quad E t i l v) := by
  rw [quad_bracket h hv]
  simp only [quad_apply,eq_comm (a := k) (b := j)]
  split_ifs <;> simp only [map_sub,map_add,map_smul,map_zero] <;> module

/-- The entrywise exchange identity for arbitrary real spectral parameters. -/
theorem auxiliary_exchange (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (z w : ℝ) (i j k l : Fin n) :
    let P := fun x ↦ quad E (offset p n - x)
    ((z : ℂ) - w) • P z i j (P w k l v) + P z k j (P w i l v) =
      ((z : ℂ) - w) • P w k l (P z i j v) + P w k j (P z i l v) := by
  have he := quad_exchange h hv (offset p n - z) (offset p n - w) i j k l
  rw [commutator_apply,Complex.ofReal_sub,Complex.ofReal_sub,
    sub_sub_sub_cancel_left,smul_sub] at he
  dsimp only
  rw [sub_eq_sub_iff_add_eq_add] at he
  rw [he,add_comm]

end Upq
