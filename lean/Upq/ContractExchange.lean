import Upq.Fusion

/-! # Exchange for the numerical contraction factors in Section 14 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    {E : Fin d → Module.End ℂ V} {i j k : Fin d} {u : ℝ}

structure Contractions (n : ℕ) (J : Fin d → Fin d → Module.End ℂ V)
    (B : Fin d → ℝ → Module.End ℂ V) (E : Fin d → Module.End ℂ V) : Prop where
  square : ∀ i v, E i (E i v) = (n:ℂ) • E i v
  two : ∀ i j, i ≠ j → ∀ v, E i (E j v) = E i (J i j v)
  change : ∀ i j k v, J i j (E k v) = E (swap i j k) (J i j v)
  apart : ∀ i j, i ≠ j → ∀ t v, E i (B j t v) = B j t (E i v)

def correction (E : Fin d → Module.End ℂ V) (i : Fin d) (t : ℝ) : Module.End ℂ V :=
  (t:ℂ) • 1 - E i

theorem correction_apply (E : Fin d → Module.End ℂ V) (i : Fin d) (t : ℝ) (v : V) :
    correction E i t v = (t:ℂ) • v - E i v := rfl

namespace Contractions
variable (c : Contractions n J B E)
include c

theorem interchange (h : Permutations J) (hij : i ≠ j) (u s t : ℝ) (v : V) :
    numerical (J i j) (s-t) (correction E i (u+s) (correction E j (u+t) v)) =
    correction E j (u+t) (correction E i (u+s) (numerical (J i j) (s-t) v)) := by
  have h₁ := c.change i j i
  have h₂ := c.change i j j
  simp only [swap_apply_left,swap_apply_right] at h₁ h₂
  simp only [numerical_apply,correction_apply,map_smul,map_sub,map_add,
    h₁,h₂,c.two i j hij,c.two j i hij.symm,h.symmetric j i,
    Complex.ofReal_add,Complex.ofReal_sub]
  module

theorem nonsingular (hu : u ≠ 0) (hn : u ≠ n) (i : Fin d) :
    Function.Injective (correction E i u) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  rw [correction_apply,sub_eq_zero] at hv
  have he := congrArg (E i) hv
  rw [map_smul,c.square] at he
  have hz : E i v = 0 :=
    (smul_eq_zero.mp (show ((u:ℂ)-n) • E i v = 0 by rw [sub_smul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hn))
  rw [hz] at hv
  exact (smul_eq_zero.mp hv).resolve_left (by exact_mod_cast hu)

end Contractions
end Fusion
end Upq.Hermitian
