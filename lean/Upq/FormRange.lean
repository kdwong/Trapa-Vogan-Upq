import Upq.ConstantRadical

/-! # Continuation with a fixed image -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Two Hermitian forms with the same image have the same radical. -/
theorem ker_of_range {F Q : Module.End ℂ V} (hf : F.IsSymmetric) (hq : Q.IsSymmetric)
    (hi : LinearMap.range F ≤ LinearMap.range Q) : ker Q ≤ ker F := by
  intro x hx
  rw [mem_ker] at hx ⊢
  obtain ⟨y,hy⟩ := hi (LinearMap.mem_range_self F (F x))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [hf, ← hy, ← hq, hx, inner_zero_left]

theorem ker_mul_of_onto {Q T : Module.End ℂ V} (hq : Q.IsSymmetric)
    (h : (Q * T).IsSymmetric) (ht : Function.Surjective T) : ker (Q * T) = ker Q := by
  apply le_antisymm
  · apply ker_of_range hq h
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := ht x
    exact ⟨y,rfl⟩
  · apply ker_of_range h hq
    rintro _ ⟨x,rfl⟩
    exact ⟨T x,rfl⟩

variable [FiniteDimensional ℂ V]

/-- Recover the sign of $Q$ by joining a right factor to the identity. -/
theorem cancel_path {Q : Module.End ℂ V} (hq : Q.IsSymmetric)
    (T : ℝ → Module.End ℂ V) (hc : Continuous (fun p : ℝ × V ↦ T p.1 p.2))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, (Q * T t).IsSymmetric)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, Function.Surjective (T t))
    (h₀ : (Q * T 0).IsPositive) (h₁ : T 1 = 1) : Q.IsPositive := by
  have he (t) (ht : t ∈ Icc (0 : ℝ) 1) :=
    ker_mul_of_onto hq (hs t ht) (ho t ht)
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hp := continuation (fun t ↦ Q * T t)
    (Q.continuous_of_finiteDimensional.comp hc) hs h₀
    (fun t ht ↦ ((he 0 hz).trans (he t ht).symm).le)
    (fun t ht ↦ ((he t ⟨ht.1.le,ht.2.le⟩).trans (he 0 hz).symm).le)
  simpa only [h₁,mul_one] using hp

end Upq.Hermitian
