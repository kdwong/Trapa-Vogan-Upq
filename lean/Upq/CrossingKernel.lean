import Upq.CrossingSign

/-! # Nonnegativity on the kernel, including the final parameter -/

noncomputable section
open LinearMap Module.End Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable {A B : ℝ → Module.End ℂ V} {M : Module.End ℂ V} {s t : ℝ} {x v : V}
namespace Crossing

theorem on_kernel (h : Crossing A B M) (ht : t ∈ Ioc (0:ℝ) 1) (hv : A t v = 0) :
    0 ≤ square (B t) v := by
  by_contra! hn
  have hh : 0 < (⟪-B t v,v⟫_ℂ).re := by
    rw [inner_neg_left,Complex.neg_re]
    exact neg_pos.mpr hn
  obtain ⟨x,hx,he⟩ := choose_joint (h.left t) (h.right t) (h.comm t) _ _ hh
  have hp := pos_of_mul_pos_right (hh.trans_le he) (Nat.cast_nonneg _)
  have he' : ⟪v,x⟫_ℂ ≠ 0 := by
    intro hz
    simp only [crossingPair,← inner_conj_symm x v,hz,map_zero,mul_zero,
      Complex.zero_re,lt_self_iff_false] at hp
  have ea := h.left t v x
  rw [hv,hx.2.1,inner_zero_left,inner_smul_right] at ea
  have hz : square (A t) x = 0 := by
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ea.symm).resolve_right he')
  have hb := h.sign ht hx hz.le
  rw [crossingPair,inner_neg_left,h.right t,hx.2.2,inner_smul_right,neg_mul,mul_assoc,
    ← inner_conj_symm x v,Complex.mul_conj,Complex.neg_re,Complex.re_ofReal_mul,
    Complex.ofReal_re] at hp
  exact (neg_pos.mp hp).not_ge (mul_nonneg hb (Complex.normSq_nonneg _))

end Crossing
end Upq.Hermitian
