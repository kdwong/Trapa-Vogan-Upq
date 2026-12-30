import Upq.MonicPath

/-! # Positivity by regular continuation from infinity -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The leading form is H, and the argument of R is the distance from
the left endpoint. Only the kernel at that endpoint may be larger. -/
theorem monic_positive {H : Module.End ℂ V} (R : ℝ → Module.End ℂ V)
    (h₀ : H.IsPositive) (hs : ∀ r, (R r).IsSymmetric)
    (he : ∀ r x, R r x = (r : ℂ)^2 • H x +
      (r : ℂ) • (R 1 x - R 0 x - H x) + R 0 x)
    (hk : ∀ r, ker H ≤ ker (R r)) (hr : ∀ r, 0 < r → ker (R r) ≤ ker H) :
    (R 0).IsPositive := by
  let B := path H (R 0) (R 1)
  have hb : B 0 = H := path_zero _ _ _
  have hb' {t : ℝ} (ht : 0 < t) : B t = (t : ℂ)^2 • R ((1-t)/t) := path_eq ht (he _)
  rw [← path_one H (R 0) (R 1)]
  apply continuation B (path_continuous _ _ _)
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,hb]
      exact h₀.1
    rw [hb' h]
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,
      map_pow,Complex.conj_ofReal,hs]
  · rw [hb]
    exact h₀
  · intro t ht
    rw [hb]
    rcases ht.1.eq_or_lt with h|h
    · rw [← h,hb]
    intro x hx
    rw [hb' h,mem_ker,LinearMap.smul_apply,show R ((1-t)/t) x = 0 from hk _ hx,smul_zero]
  · intro t ht
    rw [hb,hb' ht.1]
    intro x hx
    have hn : (t : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.1.ne')
    rw [mem_ker,LinearMap.smul_apply] at hx
    exact hr _ (div_pos (sub_pos.mpr ht.2) ht.1) ((smul_eq_zero.mp hx).resolve_left hn)

end Upq.Hermitian
