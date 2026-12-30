import Upq.JointSolve

/-! # Solvability modulo the radical after a nonnegative perturbation -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {P T R : Module.End ℂ V}

omit [FiniteDimensional ℂ V] in
theorem adjoint_radical (hp : P.IsSymmetric) (ht : (P*T).IsSymmetric) {x : V}
    (hx : P x = 0) : P (T x) = 0 := by
  apply ext_inner_right ℂ
  intro y
  rw [← Module.End.mul_apply,ht x,Module.End.mul_apply,← hp,hx,inner_zero_left,inner_zero_left]

theorem solve_perturbed (hp : P.IsPositive) (hq : (P*T).IsPositive)
    (hr : (P*T*R).IsPositive) {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) (x : V) :
    ∃ y : V, (P*T) (T y + (m:ℂ) • R y + (s:ℂ) • y - x) = 0 := by
  let N := T + (m:ℂ) • R + (s:ℂ) • (1 : Module.End ℂ V)
  have hk (w : V) (_ : w ∈ (⊤ : Submodule ℂ V)) (e : (P*T) (N w) = 0) :
      (P*T) w = 0 := by
    have he := congrArg (fun v ↦ (⟪v,w⟫_ℂ).re) e
    have ht : ⟪(P*T) (T w),w⟫_ℂ = ⟪P (T w),T w⟫_ℂ := by
      rw [hq.1,Module.End.mul_apply,← hp.1]
    have hv : 0 ≤ (⟪(P*T) (R w),w⟫_ℂ).re := hr.2 w
    simp only [N,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul,
      inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,ht,
      inner_zero_left,Complex.zero_re] at he
    apply null hq
    exact le_antisymm (le_of_mul_le_mul_left (by
      rw [mul_zero]
      linarith [mul_nonneg hm hv,show 0 ≤ (⟪P (T w),T w⟫_ℂ).re from hp.2 (T w)]) hs) (hq.2 w)
  obtain ⟨y,_,he⟩ := solve_on_image (fun _ _ ↦ Submodule.mem_top) hk (Submodule.mem_top (R := ℂ) (x := x))
  exact ⟨y,by rw [map_sub]; exact sub_eq_zero.mpr he⟩

end Upq.Hermitian
