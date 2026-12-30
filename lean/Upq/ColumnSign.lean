import Upq.ColumnRecovery

/-! # A positivity criterion for two complementary columns -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V U : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U]

theorem columns_orthogonal {H K : Module.End ℂ V} {d e : U →ₗ[ℂ] V} {S : Module.End ℂ U}
    (hh : H.IsSymmetric) (hk : (H*K).IsSymmetric) (hd : ∀ x, K (d x) = d x)
    (he : ∀ x, K (e x) = e (S x) + e x) (hs : Function.Surjective S) (x : U) :
    adjoint d (H (e x)) = 0 := by
  obtain ⟨v,rfl⟩ := hs x
  apply ext_inner_right ℂ
  intro y
  have h := hk (e v) (d y)
  rw [Module.End.mul_apply,Module.End.mul_apply,hd,he,map_add,inner_add_left,
    ← hh (e v) (d y)] at h
  rw [adjoint_inner_left,inner_zero_left]
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem sum_null {R W : Module.End ℂ U} (hr : R.IsPositive) (hw : W.IsPositive)
    {s : ℝ} (hs : 0 < s) {x : U} (hz : W x + (s:ℂ) • R x = 0) : R x = 0 := by
  have h := congrArg (fun y ↦ (⟪y,x⟫_ℂ).re) hz
  simp only [inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,
    Complex.re_ofReal_mul,inner_zero_left,Complex.zero_re] at h
  apply null hr
  have h₀ : 0 ≤ (⟪W x,x⟫_ℂ).re := hw.2 x
  exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hs) (hr.2 x)

/-- The identity $RYM=WY$ compares the first column with a nonnegative
pair of forms on the two separate factors. Neither form is required to be nonsingular. -/
theorem column_sign {H K P : Module.End ℂ V} {d e : U →ₗ[ℂ] V} {S M Y R W : Module.End ℂ U}
    (hh : H.IsSymmetric) (hk : (H*K).IsSymmetric) (hp : (H*P).IsPositive)
    (hj : NoJointCovector K P) (hd : ∀ x, K (d x) = d x)
    (he : ∀ x, K (e x) = e (S x) + e x) (hs : Function.Surjective S)
    (hc : ∀ x, P (d x) = d (M x) + e (Y x))
    (hr : R.IsPositive) (hw : W.IsPositive) (hi : ker R ≤ ker W)
    (hy : ∀ x, R (Y (M x)) = W (Y x))
    (hz : ∀ x, R x = 0 → H (e x) = 0) :
    (adjoint d ∘ₗ (H*K) ∘ₗ d).IsPositive := by
  have hf : (H*K) ∘ₗ d = H ∘ₗ d := by
    apply LinearMap.ext
    intro x
    rw [comp_apply,Module.End.mul_apply,hd,comp_apply]
  rw [hf]
  apply recover_column (M := M) (J := R*Y) hh hk hp hj hd
  · intro x
    rw [hc,map_add,map_add,columns_orthogonal hh hk hd he hs,add_zero]
  · intro x hx
    change R (Y x) = 0 at hx
    rw [Module.End.mul_apply,hy,hc,map_add,hz _ hx,add_zero]
    exact ⟨hi hx,rfl⟩
  · intro s ht x hx
    rw [Module.End.mul_apply,map_add,map_smul,map_add,map_smul,hy] at hx
    exact sum_null hr hw ht hx

end Upq.Hermitian
