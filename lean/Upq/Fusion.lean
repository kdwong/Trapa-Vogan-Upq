import Upq.Numerical

/-! # Signed transpositions and the hypotheses of Lemma 7.4

The sign is absorbed in each transposition. The argument of each
operator starts at zero, in the positive or the negative direction. -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}

structure Permutations (J : Fin d → Fin d → Module.End ℂ V) : Prop where
  symmetric : ∀ i j, J i j = J j i
  twice : ∀ i j x, J i j (J i j x) = x
  change : ∀ i j k l x, J i j (J k l x) = J (swap i j k) (swap i j l) (J i j x)

structure Fusion (H : Module.End ℂ V) (J : Fin d → Fin d → Module.End ℂ V)
    (B : Fin d → ℝ → Module.End ℂ V)  : Prop extends Permutations J where
  metric : H.IsPositive
  swapAdj : ∀ i j, (H * J i j).IsSymmetric
  adj : ∀ i t, (H * B i t).IsSymmetric
  positive : ∀ i, (H * B i 0).IsPositive
  cont : ∀ i, Continuous fun p : ℝ × V ↦ B i p.1 p.2
  regular : ∀ i (k : ℕ) (t : ℝ), t ∈ Ioo (0:ℝ) 1 → Function.Injective (B i (t+k))
  action : ∀ i j k t x, J i j (B k t x) = B (swap i j k) t (J i j x)
  exchange : ∀ i j, i ≠ j → ∀ s t v, numerical (J i j) (s-t) (B i s (B j t v)) =
    B j t (B i s (numerical (J i j) (s-t) v))

namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    (h : Fusion H J B)

include h
theorem away {i j k : Fin d} (hi : k ≠ i) (hj : k ≠ j) (t : ℝ) (x : V) :
    J i j (B k t x) = B k t (J i j x) := by
  rw [h.action,swap_apply_of_ne_of_ne hi hj]

theorem away_num {i j k : Fin d} (hi : k ≠ i) (hj : k ≠ j) (s t : ℝ) (x : V) :
    numerical (J i j) s (B k t x) = B k t (numerical (J i j) s x) := by
  rw [numerical_apply,h.away hi hj,numerical_apply,map_add,map_smul]

theorem reverse {i j : Fin d} (hne : i ≠ j) (t : ℝ) (x : V) :
    B i 0 (B j t (numerical (J i j) t x)) = numerical (J i j) t (B j t (B i 0 x)) := by
  simpa only [sub_zero,h.symmetric j i] using (h.exchange j i hne.symm t 0 x).symm

end Fusion
end Upq.Hermitian
