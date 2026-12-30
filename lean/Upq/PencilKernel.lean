import Upq.Pencil

/-! # The kernel inclusion and the initial sign -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}

namespace Interchange
variable (h : Interchange M J B) (hs : Function.Surjective F)
    (hf : ∀ v, adjoint F (F v) = M v)
include h hs hf

theorem kernel {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ker (conjugateBy F (B t)) ≤ ker (conjugateBy F (pencil J t)) := by
  intro x hx
  have he : F (B t (adjoint F x)) = 0 := hx
  apply adjoint_zero hs
  rw [conjugate_apply,hf]
  apply h.regular _ ht
  rw [← h.exchange,← hf,he,map_zero,map_zero,map_zero]

theorem start (x : W) (hx : square (conjugateBy F (pencil J 0)) x < 0) :
    0 < square (conjugateBy F (B 0)) x := by
  rw [conjugate_square] at hx ⊢
  refine lt_of_le_of_ne (h.initial.2 _) ?_
  intro he
  have hm : adjoint F x ∈ M.range := by
    obtain ⟨v,rfl⟩ := hs x
    exact ⟨v,(hf v).symm⟩
  have hz := h.zero _ hm (null h.initial he.symm)
  simp only [square,pairRe,pencil_apply,Complex.ofReal_zero,zero_smul,zero_sub,
    inner_neg_left,Complex.neg_re] at hx hz
  exact (neg_neg_iff_pos.mp hx).ne hz.symm

omit h hf in
theorem strict (x : W) (hx : ‖x‖ = 1) : 0 < square (F ∘ₗ adjoint F) x := by
  have hn : adjoint F x ≠ 0 := fun e ↦ by simp [adjoint_zero hs e] at hx
  rw [square,pairRe,comp_apply,← adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  change 0 < (((‖adjoint F x‖ : ℝ) : ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)

end Interchange
end Upq.Hermitian
