import Upq.ExchangeSeries
import Upq.CompactDifferential

/-! # Local nilpotence of the diagonal compact raising operator -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem nilpotent [FiniteDimensional ℂ V] {A B : End ℂ V}
    (h : A * B - B * A = B) : ∃ n : ℕ, B ^ n = 0 := by
  let D : End ℂ (End ℂ V) := LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
  have he (n : ℕ) : A * B^n - B^n * A = (n : ℂ) • (B^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_smul,one_smul,← smul_mul_assoc,← ih]
      linear_combination (norm := noncomm_ring) B^n * h
  by_contra! hn
  apply Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))
  apply D.finite_hasEigenvalue.subset
  rintro _ ⟨k,rfl⟩
  exact End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr
    ⟨End.mem_eigenspace_iff.mpr (he k),hn k⟩)

theorem locally_nilpotent {A B : End ℂ V}
    (h : ∀ v, A (B v) - B (A v) = B v) (v : V)
    (U : Submodule ℂ V) [FiniteDimensional ℂ U] (hv : v ∈ U)
    (ha : ∀ u ∈ U, A u ∈ U) (hb : ∀ u ∈ U, B u ∈ U) : ∃ n : ℕ, (B ^ n) v = 0 := by
  let C := A.restrict ha
  let D := B.restrict hb
  have hd : C * D - D * C = D := LinearMap.ext fun x ↦ Subtype.ext (h x)
  obtain ⟨n,hn⟩ := nilpotent hd
  have val (m : ℕ) (x : U) : ((D ^ m) x).val = (B ^ m) x.val := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ' B,End.mul_apply,End.mul_apply,← ih]; rfl
  exact ⟨n,(val n ⟨v,hv⟩).symm.trans (by rw [hn]; rfl)⟩

end Transposition
end Upq.Angular
end
