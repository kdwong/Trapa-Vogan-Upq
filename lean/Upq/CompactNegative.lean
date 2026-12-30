import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # Negative subrepresentations of finite-dimensional compact representations -/

noncomputable section
open ClassicalFPP Module.End
open scoped ComplexConjugate
namespace Upq.Compact

/-- Let `B` be an invariant positive definite form. If the invariant Hermitian form
`H` has a negative square, the least eigenspace of its Riesz operator relative to
`B` is a nonzero invariant subspace on which `H` is negative definite. -/
theorem negative_eigenspace {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ K V)
    (B H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : B.IsSymm) (hh : H.IsSymm)
    (hpos : ∀ v, v ≠ 0 → 0 < (B v v).re)
    (hB : ∀ k v w, B (ρ k v) (ρ k w) = B v w)
    (hH : ∀ k v w, H (ρ k v) (ρ k w) = H v w)
    (x : V) (hx : (H x x).re < 0) :
    ∃ N : Submodule ℂ V, N ≠ ⊥ ∧ (∀ k v, v ∈ N → ρ k v ∈ N) ∧
      ∀ v ∈ N, v ≠ 0 → (H v v).re < 0 := by
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore B hb hpos
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  let A := pairingIntertwiner ρ ρ hB H hH
  let T : Module.End ℂ V := A.toLinearMap
  have ht (v w) : inner ℂ (T v) w = H v w := pairingIntertwiner_eval ρ ρ hB H hH v w
  have hs : T.IsSymmetric := by
    intro v w
    rw [ht, ← inner_conj_symm, ht, hh.eq]
  have h0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  let : Nontrivial V := ⟨x,0,h0⟩
  let q (v : {v : V // v ≠ 0}) := (inner ℂ (T v) v).re / ‖(v : V)‖ ^ 2
  let r := ⨅ v, q v
  have hr : r < 0 := by
    have hl : BddBelow (Set.range q) := by
      refine ⟨-‖(LinearMap.toContinuousLinearMap T)‖, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact (abs_le.mp ((LinearMap.toContinuousLinearMap T).rayleighQuotient_le_norm v)).1
    apply lt_of_le_of_lt (ciInf_le hl ⟨x,h0⟩)
    exact div_neg_of_neg_of_pos (by rw [ht]; exact hx) (pow_pos (norm_pos_iff.mpr h0) 2)
  refine ⟨T.eigenspace (r : ℂ), hs.hasEigenvalue_iInf_of_finiteDimensional, ?_, ?_⟩
  · intro k v hv
    rw [mem_eigenspace_iff] at hv ⊢
    exact (A.isIntertwining _ _ k v).trans (by rw [show A v = _ from hv, map_smul])
  intro v hv h0
  rw [← ht, mem_eigenspace_iff.mp hv, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact mul_neg_of_neg_of_pos hr (hpos v h0)

end Upq.Compact
