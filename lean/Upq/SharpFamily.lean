import Upq.FusionExchange

/-! # The shifted operators, with denominators cleared -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
open Equiv
variable {d : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

def tail (J : Fin (d+1) → Fin (d+1) → Module.End ℂ V) (i j : Fin d) := J i.succ j.succ

def sharp (J : Fin (d+1) → Fin (d+1) → Module.End ℂ V)
    (B : Fin (d+1) → ℝ → Module.End ℂ V) (i : Fin d) (t : ℝ) :=
  B i.succ (t+1) * numerical (J 0 i.succ) (t+1)

theorem tail_change (i j k : Fin d) : swap i.succ j.succ k.succ = (swap i j k).succ :=
  Fin.succ_injective d |>.swap_apply i j k

include h
theorem tail_permutations : Permutations (tail J) := by
  refine ⟨fun i j ↦ h.symmetric _ _,fun i j ↦ h.twice _ _,?_⟩
  intro i j k l x
  unfold tail
  rw [h.change,tail_change,tail_change]

theorem sharp_action (i j k : Fin d) (t : ℝ) (x : V) :
    tail J i j (sharp J B k t x) = sharp J B (swap i j k) t (tail J i j x) := by
  simp only [tail,sharp,Module.End.mul_apply,numerical_apply]
  rw [h.action,tail_change,map_add,map_smul,h.change,
    swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,tail_change]

theorem sharp_regular (i : Fin d) (k : ℕ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Function.Injective (sharp J B i (t+k)) := by
  have he : t + k + 1 = t + ↑(k+1) := by push_cast; ring
  unfold sharp
  rw [he]
  apply Function.Injective.comp (h.regular i.succ (k+1) t ht)
  exact numerical_injective (h.twice _ _) (by push_cast; linarith [ht.1,Nat.cast_nonneg (α := ℝ) k])

variable [FiniteDimensional ℂ V]
theorem sharp_cont (i : Fin d) : Continuous fun p : ℝ × V ↦ sharp J B i p.1 p.2 := by
  have ht : Continuous fun p : ℝ × V ↦ p.1 + 1 := continuous_fst.add continuous_const
  exact (h.cont i.succ).comp (ht.prodMk
    (((Complex.continuous_ofReal.comp ht).smul continuous_snd).add
      ((J 0 i.succ).continuous_of_finiteDimensional.comp continuous_snd)))

end Fusion
end Upq.Hermitian
