import Upq.QuadraticBracket

/-! # The commutator of the entries of (31) -/

noncomputable section
open Finset
namespace Upq
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
open Axes

theorem commutator_rev (A B : Module.End ℂ V) : commutator A B = -commutator B A := by
  change A * B - B * A = -(B * A - A * B)
  rw [neg_sub]

theorem quad_commute (s : ℝ) (i j : Fin n) (M : Module.End ℂ V) :
    commutator M (quad E s i j) =
      (s : ℂ) • commutator M (D E i j) - commutator M (CB E i j) := by
  unfold quad
  split <;> simp [commutator_one]

theorem quad_bracket (h : TensorPair.MatrixUnits E) {v : V} (hv : FixedUpper E v)
    (s t : ℝ) (i j k l : Fin n) :
    commutator (quad E s i j) (quad E t k l) v =
      ((s : ℂ) * t) • ((if j = k then D E i l v else 0) - (if i = l then D E k j v else 0)) -
      ((s : ℂ) + t - p) • ((if j = k then CB E i l v else 0) - (if i = l then CB E k j v else 0)) +
      (CB E k j (D E i l v) - D E k j (CB E i l v)) := by
  have hc (a b c d : Fin n) : commutator (D E a b) (CB E c d) = _ := CB_covariant h a b c d
  rw [quad_commute,commutator_rev _ (D E k l),commutator_rev _ (CB E k l),
    quad_commute,quad_commute,commutator_rev (CB E k l) (CB E i j),
    commutator_rev (CB E k l) (D E i j),hc,hc]
  have hd : commutator (D E k l) (D E i j) =
      (if i = l then D E k j else 0) - (if j = k then D E i l else 0) := by
    simp [D,unit_bracket h,eq_comm]
  rw [hd]
  simp only [LinearMap.smul_apply,LinearMap.neg_apply,LinearMap.sub_apply,
    CB_bracket h hv,eq_comm (a := l) (b := i),eq_comm (a := k) (b := j)]
  split_ifs <;> (try simp only [LinearMap.zero_apply]) <;> module

end Upq
