import ClassicalFPP.CompactOrthogonality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section

open Representation
open scoped ComplexConjugate MonoidAlgebra

namespace ClassicalFPP

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Two finite-dimensional sesquilinear forms have a singular complex linear combination
when the first form is nondegenerate and the vector space is nonzero. -/
theorem exists_sesquilinear_scalar_kernel [Nontrivial W]
    (b₀ b₁ : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hb₀ : b₀.Nondegenerate) :
    ∃ a : ℂ, ∃ v : W, v ≠ 0 ∧ ∀ w, b₁ v w = a * b₀ v w := by
  let e : W ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    (Module.finBasis ℂ W).equivFun.trans
      (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ W) → ℂ)).symm
  let : NormedAddCommGroup W := NormedAddCommGroup.induced W _ e e.injective
  let : InnerProductSpace ℂ W := InnerProductSpace.induced e
  let T₀ := sesquilinearRiesz b₀
  let T₁ := sesquilinearRiesz b₁
  have hT : Function.Injective T₀ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply hb₀.1 v
    intro w
    rw [← sesquilinearRiesz_eval, hv, inner_zero_left]
  let E := LinearEquiv.ofInjectiveEndo T₀ hT
  let T : Module.End ℂ W := E.symm.toLinearMap.comp T₁
  obtain ⟨a, ha⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨conj a, v, hv.2, fun w ↦ ?_⟩
  have he : T₁ v = a • T₀ v := by
    have h := congrArg E hv.apply_eq_smul
    change E (E.symm (T₁ v)) = E (a • v) at h
    rw [E.apply_symm_apply, map_smul] at h
    exact h
  rw [← sesquilinearRiesz_eval b₁, he, inner_smul_left, sesquilinearRiesz_eval]

omit [FiniteDimensional ℂ W] in
/-- A nonzero Hermitian form can have a Hermitian complex scalar multiple only for a real scalar. -/
theorem scalar_real_of_hermitian (b₀ b₁ : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hs₀ : b₀.IsSymm) (hs₁ : b₁.IsSymm) (hne : b₀ ≠ 0)
    {a : ℂ} (ha : b₁ = a • b₀) : ∃ r : ℝ, a = r := by
  apply Complex.conj_eq_iff_real.mp
  by_contra h
  apply hne
  ext v w
  have hvw := hs₁.eq w v
  rw [ha] at hvw
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, hs₀.eq w v] at hvw
  exact (mul_eq_mul_right_iff.mp hvw).resolve_left h


/-- On an irreducible compact type, a nonzero invariant Hermitian form
has a real normalization equal to the fixed positive invariant form. -/
theorem exists_real_normalization_on_compact_type {K : Type*} [Group K]
    (τ : Representation ℂ K W) [IsIrreducible τ]
    (b H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hpos : ∀ w, w ≠ 0 → 0 < (b w w).re)
    (hbinv : ∀ k v w, b (τ k v) (τ k w) = b v w)
    (hH : H.IsSymm) (hHinv : ∀ k v w, H (τ k v) (τ k w) = H v w) (hne : H ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ (r : ℂ) • H = b := by
  let : InnerProductSpace.Core ℂ W := positiveHermitianCore b hb hpos
  let : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore inferInstance
  let T := pairingIntertwiner τ τ hbinv H hHinv
  let I := IntertwiningMap.id τ
  have hI : I ≠ 0 := by
    have : Nontrivial W := IsSimpleModule.nontrivial ℂ[K] τ.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    exact fun h ↦ hv (DFunLike.congr_fun h v)
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' I hI).mp
    (IsIrreducible.finrank_intertwiningMap_self τ) T
  have he : H = conj a • b := by
    ext v w
    have he := pairingIntertwiner_eval τ τ hbinv H hHinv v w
    change inner ℂ (T v) w = H v w at he
    rw [← ha] at he
    change inner ℂ (a • v) w = H v w at he
    rw [inner_smul_left] at he
    exact he.symm
  have hbne : b ≠ 0 := fun hz ↦ hne (by rw [he, hz, smul_zero])
  obtain ⟨r, hr⟩ := scalar_real_of_hermitian b H hb hH hbne he
  have hrne : r ≠ 0 := fun hz ↦ hne (by rw [he, hr, hz, Complex.ofReal_zero, zero_smul])
  refine ⟨r⁻¹, inv_ne_zero hrne, ?_⟩
  rw [he, hr, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hrne, Complex.ofReal_one, one_smul]
end ClassicalFPP
