import Upq.FusionRestriction

/-! # Symmetrization in one further tensor position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)


def extraSum (J : Fin (d+1) → Fin (d+1) → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i : Fin d, J 0 i.succ

def symmetrize (J : Fin (d+1) → Fin (d+1) → Module.End ℂ V) : Module.End ℂ V :=
  1 + extraSum J

theorem symmetrize_apply (x : V) : symmetrize J x = x + ∑ i : Fin d, J 0 i.succ x := by
  simp [symmetrize,extraSum,LinearMap.sum_apply]

variable {x : V}
include h

theorem extra_distinct (hx : x ∈ Fixed (tail J)) {i j : Fin d} (hne : i ≠ j) :
    J 0 i.succ (J 0 j.succ x) = J 0 j.succ x := by
  have ee := h.change 0 j.succ j.succ i.succ x
  rw [swap_apply_right,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_injective d |>.ne hne),
    show J j.succ i.succ x = x from hx _ _ hne.symm] at ee
  exact ee.symm

theorem symmetrize_extra (hx : x ∈ Fixed (tail J)) (i : Fin d) :
    J 0 i.succ (symmetrize J x) = symmetrize J x := by
  rw [symmetrize_apply,← add_sum_erase univ (fun j : Fin d ↦ J 0 j.succ x) (mem_univ i),
    map_add,map_add,h.twice,map_sum]
  have he : ∑ j ∈ univ.erase i, J 0 i.succ (J 0 j.succ x) = ∑ j ∈ univ.erase i, J 0 j.succ x :=
    sum_congr rfl fun j hj ↦ h.extra_distinct hx (mem_erase.mp hj).1.symm
  rw [he,add_left_comm]

theorem symmetrize_fixed (hx : x ∈ Fixed (tail J)) : symmetrize J x ∈ Fixed J := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => exact h.symmetrize_extra hx j
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [h.symmetric,h.symmetrize_extra hx]
    | succ j =>
      have he := h.change 0 i.succ 0 j.succ (symmetrize J x)
      rw [h.symmetrize_extra hx,h.symmetrize_extra hx,swap_apply_left,
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hij.symm] at he
      exact he.symm

omit h in
theorem fixed_tail (hx : x ∈ Fixed J) : x ∈ Fixed (tail J) :=
  fun _ _ hij ↦ hx _ _ ((Fin.succ_injective d).ne hij)

omit h in
theorem symmetrize_full (hx : x ∈ Fixed J) : symmetrize J x = (d+1 : ℂ) • x := by
  rw [symmetrize_apply,show (∑ i : Fin d, J 0 i.succ x) = ∑ _i : Fin d, x from
    sum_congr rfl fun i _ ↦ hx _ _ (Fin.succ_ne_zero i).symm]
  simp [add_smul,add_comm,Nat.cast_smul_eq_nsmul]

theorem extra_fixed_sum (hx : x ∈ Fixed (tail J)) : extraSum J x ∈ Fixed (tail J) := by
  simpa [symmetrize] using (Fixed (tail J)).sub_mem (fixed_tail (h.symmetrize_fixed hx)) hx

end Fusion
end Upq.Hermitian
