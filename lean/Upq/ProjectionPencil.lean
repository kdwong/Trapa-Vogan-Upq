import Upq.WeightedPencil

/-! # Positivity on the eigenspace at the end of the crossing -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}
variable {H : Module.End ℂ V} {N K : Module.End ℂ W} {D : ℝ → Module.End ℂ W}


namespace Interchange
variable (h : Interchange M J B)
include h

theorem pairs {x y : V} (hx : J x = x) (hy : J y = y) :
    ⟪M (B 1 x),y⟫_ℂ = ⟪x,M (B 1 y)⟫_ℂ := by
  have hc (v : V) : Continuous (fun t ↦ M (B t v)) :=
    M.continuous_of_finiteDimensional.comp (h.continuous.comp
      (continuous_id.prodMk (continuous_const (y := v))))
  suffices e : (fun t ↦ ⟪M (B t x),y⟫_ℂ) = fun t ↦ ⟪x,M (B t y)⟫_ℂ from congrFun e 1
  apply Continuous.ext_on (dense_compl_singleton 1) ((hc x).inner continuous_const)
    (continuous_const.inner (hc y))
  intro t ht
  have hn : (t:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show t ≠ 1 from ht))
  have e := congrArg (fun u ↦ ⟪u,y⟫_ℂ) (h.exchange t x)
  simp only [pencil_apply,hx,map_sub,map_smul,inner_sub_left,inner_smul_left,
    Complex.conj_ofReal,h.symm _ y,hy,h.adj t (M x) y,h.positive.1 x (B t y)] at e
  apply mul_left_cancel₀ hn
  simpa only [sub_mul,one_mul] using e

theorem projected {Z : Module.End ℂ V} (hz : Z.IsSymmetric) (hk : ∀ x, J (Z x) = Z x)
    (hf : ∀ x, Z (M (B 1 (Z x))) = M (B 1 (Z x))) (hi : ∀ x, Z (Z x) = Z x) :
    (M * B 1 * Z).IsPositive := by
  have hp : Z.IsPositive := by
    refine ⟨hz,fun x ↦ ?_⟩
    have he := hz (Z x) x
    rw [hi] at he
    rw [he]
    exact inner_self_nonneg
  have hs : (M * B 1 * Z).IsSymmetric := by
    intro x y
    simp only [Module.End.mul_apply]
    rw [← hf x,hz,h.pairs (hk x) (hk y),hz,hf y]
  apply (intersection h.positive hp (h.adj 1) hs).mpr
  rintro x ⟨hx,y,hy⟩
  apply h.boundary hx
  rw [← hy,hk]

end Interchange
end Upq.Hermitian
