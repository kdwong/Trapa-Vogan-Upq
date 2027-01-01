import Upq.GridCross
import Upq.GridLayers

/-! # Vanishing of the mixed Casimir forces minimum degree -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}

theorem mixed_expansion (f : Poly p q r s) :
    mixedCasimir p q r s f =
      ∑ i, ∑ j, if sign i = sign j then first r s True i j (first r s False i j f)
        else 0 := by
  simp only [mixedCasimir,LinearMap.sum_apply,cross_interaction,first_interaction]
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, interaction f i j a b := sum_congr rfl fun a _ ↦ sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, interaction f i j a b := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ sum_comm
    _ = _ := sum_congr rfl fun i _ ↦ sum_comm

theorem mixed_zero {w : Index p q → ℝ} {f : Poly p q r s}
    (hf : f ∈ upperRows r s w) (h : mixedCasimir p q r s f = 0) :
    Homogeneous (∑ i, |w i|) f := by
  apply harmonic_degree hf
  have he := congrArg (fun k ↦ (fischer f k).re) h
  simpa only [mixed_expansion,map_sum,Complex.re_sum,apply_ite (fischer f),map_zero,apply_ite Complex.re,
    Complex.zero_re,mixedTerm] using he

theorem mixed_injective {w : Index p q → ℝ} {d : ℝ} (h : d ≠ ∑ i, |w i|) :
    Set.InjOn (mixedCasimir p q r s) ↑(layer p q r s d ⊓ upperRows r s w) := by
  intro f hf k hk he
  have hu := Submodule.sub_mem (layer p q r s d ⊓ upperRows r s w) hf hk
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨m,hm⟩ := support_nonempty.mpr hn
  have hh := mixed_zero hu.2 (by rw [map_sub,he,sub_self])
  exact h (((mem_layer _ _).mp hu.1 m hm).symm.trans (hh m hm))

end Upq.Oscillator.Grid
end
