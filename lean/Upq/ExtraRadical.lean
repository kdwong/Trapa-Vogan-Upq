import Upq.ExtraSum

/-! # Orthogonality at the common parameter in Lemma 12.3 -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

include h

theorem later_first {x : V} (hx : x ∈ Fixed (tail J)) (i : Fin d) :
    laterProduct B x ∈ (B i.succ 0).range := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have he : laterProduct B x ∈ (B (0 : Fin (d+1)).succ 0).range := by
      simp only [laterProduct,products,List.ofFn_succ,List.prod_cons,Module.End.mul_apply,
        Fin.val_zero,Nat.cast_zero]
      exact mem_range_self _ _
    by_cases hi : i = 0
    · subst i
      exact he
    obtain ⟨y,hy⟩ := he
    refine ⟨J (0 : Fin (d+1)).succ i.succ y,?_⟩
    have hf := h.action (0 : Fin (d+1)).succ i.succ (0 : Fin (d+1)).succ 0 y
    rw [swap_apply_left,hy] at hf
    exact hf.symm.trans (h.later_fixed hx 0 i (Ne.symm hi))

theorem extra_orthogonal {x : V} (hx : x ∈ Fixed (tail J))
    (hz : H (B 0 0 (laterProduct B x)) = 0) :
    ⟪H (extraSum J (laterProduct B x)),laterProduct B x⟫_ℂ = 0 := by
  rw [extraSum,LinearMap.sum_apply,map_sum,sum_inner]
  apply sum_eq_zero
  intro i _
  obtain ⟨y,hy⟩ := h.later_first hx i
  have he : J 0 i.succ (laterProduct B x) = B 0 0 (J 0 i.succ y) := by
    rw [← hy,h.action,swap_apply_right]
  rw [he,← Module.End.mul_apply,h.adj 0 0 _ (laterProduct B x),show (H*B 0 0) (laterProduct B x) = 0 from hz,
    inner_zero_right]

theorem extra_symmetric : (H*extraSum J).IsSymmetric := by
  intro x y
  simp only [extraSum,Module.End.mul_apply,LinearMap.sum_apply,map_sum,sum_inner,inner_sum]
  exact sum_congr rfl fun i _ ↦ h.swapAdj 0 i.succ x y

end Fusion
end Upq.Hermitian
