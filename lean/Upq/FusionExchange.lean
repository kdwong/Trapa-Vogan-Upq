import Upq.FusionAdjoint

/-! # Interchange after the modification in equation (38) -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}

namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    (h : Fusion H J B)

include h

theorem braid {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s t : ℝ) (x : V) :
    numerical (J i j) (s-t) (numerical (J k i) s (numerical (J k j) t x)) =
      numerical (J k j) t (numerical (J k i) s (numerical (J i j) (s-t) x)) := by
  apply yang_baxter
  · intro v
    rw [h.change,swap_apply_of_ne_of_ne hik.symm hjk.symm,swap_apply_left]
  · intro v
    rw [h.change,swap_apply_of_ne_of_ne hik.symm hjk.symm,swap_apply_right]
  · intro v
    rw [h.symmetric i j,h.change k j j i,swap_apply_right,
      swap_apply_of_ne_of_ne hik hij]
  · intro v
    rw [h.change k i i j,swap_apply_right,swap_apply_of_ne_of_ne hjk hij.symm]

theorem sharp_exchange {i j k : Fin d} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s t : ℝ) (x : V) :
    numerical (J i j) (s-t)
      (B i s (numerical (J k i) s (B j t (numerical (J k j) t x)))) =
    B j t (numerical (J k j) t
      (B i s (numerical (J k i) s (numerical (J i j) (s-t) x)))) := by
  rw [h.away_num hjk hij.symm,h.exchange i j hij,h.braid hij hik hjk,
    h.away_num hik hij]

end Fusion
end Upq.Hermitian
