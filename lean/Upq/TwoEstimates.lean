import Upq.JointSolve

/-! # Simultaneous use of two nonnegative estimates on a subspace -/

noncomputable section
open LinearMap
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {S : Submodule ℂ V} {P : Submodule ℂ W}
  {B R U : Module.End ℂ V} {Y : W →ₗ[ℂ] V} {G C D : V →ₗ[ℂ] W}
  {h v s : ℝ}

theorem two_estimates
    (hb : ∀ x ∈ S, 0 ≤ (⟪B x,x⟫_ℂ).re)
    (hn : ∀ x ∈ S, (⟪B x,x⟫_ℂ).re = 0 → B x = 0)
    (hr : ∀ x ∈ S, R x ∈ S) (hu : ∀ x ∈ S, U x ∈ S)
    (h₁ : ∀ x ∈ S, 0 ≤ (⟪B (R x),x⟫_ℂ).re)
    (h₂ : ∀ x ∈ S, 0 ≤ (⟪B (U x),x⟫_ℂ).re)
    (hh : 0 < h) (hv : 0 < v) (hs : 0 < s)
    {y : V} (hy : y ∈ S) :
    ∃ x ∈ S, B ((h:ℂ) • R x + (v:ℂ) • U x + (s:ℂ) • x) = B y := by
  let Z := (h:ℂ) • R + (v:ℂ) • U + (s:ℂ) • (1 : Module.End ℂ V)
  have he (x : V) : Z x = (h:ℂ) • R x + (v:ℂ) • U x + (s:ℂ) • x := rfl
  have hz (x : V) (hx : x ∈ S) : Z x ∈ S :=
    S.add_mem (S.add_mem (S.smul_mem _ (hr x hx)) (S.smul_mem _ (hu x hx))) (S.smul_mem _ hx)
  have hk (x : V) (hx : x ∈ S) (e : B (Z x) = 0) : B x = 0 := by
    have heq := congrArg (fun w ↦ (⟪w,x⟫_ℂ).re) e
    simp only [he,map_add,map_smul,inner_add_left,inner_smul_left,Complex.conj_ofReal,
      Complex.add_re,Complex.re_ofReal_mul,inner_zero_left,Complex.zero_re] at heq
    apply hn _ hx
    exact le_antisymm (le_of_mul_le_mul_left (by
      rw [mul_zero]
      linarith [mul_nonneg hh.le (h₁ x hx),mul_nonneg hv.le (h₂ x hx)]) hs) (hb _ hx)
  exact solve_on_image hz hk hy

end Upq.Hermitian
