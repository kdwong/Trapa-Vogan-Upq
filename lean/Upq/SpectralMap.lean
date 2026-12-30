import Upq.CompactModule

/-! # A real scalar function of a Hermitian endomorphism -/

noncomputable section
open LinearMap
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V}

def spectral (h : A.IsSymmetric) (f : ℝ → ℝ) : Module.End ℂ V :=
  let e := h.eigenvectorBasis rfl
  ∑ i, (f (h.eigenvalues rfl i) : ℂ) • (innerₛₗ ℂ (e i)).smulRight (e i)

theorem spectral_apply (h : A.IsSymmetric) (f : ℝ → ℝ) (x : V) :
    spectral h f x =
      ∑ i, (f (h.eigenvalues rfl i) : ℂ) •
        (⟪h.eigenvectorBasis rfl i,x⟫_ℂ • h.eigenvectorBasis rfl i) := by
  simp only [spectral,LinearMap.sum_apply,LinearMap.smul_apply,smulRight_apply]
  rfl

theorem spectral_eigen (h : A.IsSymmetric) (f : ℝ → ℝ) {x : V} {t : ℝ}
    (hx : A x = (t : ℂ) • x) : spectral h f x = (f t : ℂ) • x := by
  let e := h.eigenvectorBasis rfl
  rw [spectral_apply]
  have he : (f t : ℂ) • x = ∑ i, (f t : ℂ) • (⟪e i,x⟫_ℂ • e i) := by
    rw [← Finset.smul_sum]
    simp_rw [← OrthonormalBasis.repr_apply_apply,e.sum_repr]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h.eigenvalues rfl i = t
  · rw [hi]
  · have hv : A (e i) = ((h.eigenvalues rfl i) : ℂ) • e i :=
      h.apply_eigenvectorBasis rfl i
    have hz := h (e i) x
    rw [hv,hx,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hz
    have hn : (↑(h.eigenvalues rfl i) : ℂ) ≠ (t : ℂ) := by exact_mod_cast hi
    have h0 := (mul_eq_zero.mp (show ((h.eigenvalues rfl i : ℂ)-t)*⟪e i,x⟫_ℂ = 0 by
      rw [sub_mul,hz,sub_self])).resolve_left (sub_ne_zero.mpr hn)
    simp [← show e = h.eigenvectorBasis rfl from rfl,h0]

end Upq.Hermitian
