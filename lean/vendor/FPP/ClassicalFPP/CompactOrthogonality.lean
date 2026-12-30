import ClassicalFPP.CompactHermitian
import ClassicalFPP.FirstLevel
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RepresentationTheory.Irreducible

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace ClassicalFPP

/-- A positive definite Hermitian form defines an algebraic inner product. -/
@[instance_reducible]
def positiveHermitianCore {W : Type*} [AddCommGroup W] [Module ℂ W]
    (p : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ w, w ≠ 0 → 0 < (p w w).re) : InnerProductSpace.Core ℂ W where
  inner := fun x y ↦ p x y
  conj_inner_symm x y := hs.eq y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · simpa only [RCLike.re_to_complex] using (hp x hx).le
  add_left x y z := by simp only [map_add, LinearMap.add_apply]
  smul_left x y a := by
    rw [map_smulₛₗ, LinearMap.smul_apply]
    rfl
  definite x hx := by
    by_contra hn
    have h := hp x hn
    simp only [hx, Complex.zero_re, lt_self_iff_false] at h

variable {K U E : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (δ : Representation ℂ K U) (σ : Representation ℂ K E)
  (hσ : ∀ k v w, inner ℂ (σ k v) (σ k w) = inner ℂ v w)
  (b : U →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
  (hb : ∀ k v w, b (δ k v) (σ k w) = b v w)

/-- The Riesz correspondence for a sesquilinear pairing with finite-dimensional target. -/
def sesquilinearRiesz : U →ₗ[ℂ] E :=
  (InnerProductSpace.toDual ℂ E).symm.toLinearEquiv.toLinearMap.comp
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℂ] ℂ) ≃ₗ[ℂ] StrongDual ℂ E).toLinearMap.comp b)

theorem sesquilinearRiesz_eval (u : U) (v : E) :
    inner ℂ (sesquilinearRiesz b u) v = b u v := InnerProductSpace.toDual_symm_apply

include hσ hb in
/-- The Riesz correspondence turns an invariant sesquilinear pairing into an intertwiner. -/
def pairingIntertwiner : δ.IntertwiningMap σ := by
  let T := sesquilinearRiesz b
  have hT (u : U) (v : E) : inner ℂ (T u) v = b u v := sesquilinearRiesz_eval b u v
  refine ⟨T, fun k ↦ LinearMap.ext fun u ↦ ?_⟩
  change T (δ k u) = σ k (T u)
  apply ext_inner_right ℂ
  intro v
  have hv : σ k (σ k⁻¹ v) = v := Representation.self_inv_apply σ k v
  rw [hT, ← hv, hb, hσ, hT]

theorem pairingIntertwiner_eval (u : U) (v : E) :
    inner ℂ (pairingIntertwiner δ σ hσ b hb u) v = b u v :=
  InnerProductSpace.toDual_symm_apply

/-- Distinct types have zero invariant pairing when the target has a positive invariant form. -/
theorem invariant_pairing_zero_of_positive_reference
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ K W) [Subsingleton (δ.IntertwiningMap τ)]
    (p : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hinv : ∀ k v w, p (τ k v) (τ k w) = p v w)
    (B : U →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hB : ∀ k v w, B (δ k v) (τ k w) = B v w) (u : U) (w : W) : B u w = 0 := by
  let : InnerProductSpace.Core ℂ W := positiveHermitianCore p hs hp
  let : NormedAddCommGroup W := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore inferInstance
  have ht : pairingIntertwiner δ τ hinv B hB = 0 := Subsingleton.elim _ _
  have he := pairingIntertwiner_eval δ τ hinv B hB u w
  rw [ht] at he
  simpa only [IntertwiningMap.coe_zero, Pi.zero_apply, inner_zero_left] using he.symm

/-- The pairing vanishes on the full isotypic spaces once a positive reference form is given. -/
theorem isotypic_orthogonal_of_positive_reference
    {W V : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ K W) [Subsingleton (δ.IntertwiningMap τ)]
    (p : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hpinv : ∀ k v w, p (τ k v) (τ k w) = p v w)
    (ρ : Representation ℂ K V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hinv : ∀ k v w, B (ρ k v) (ρ k w) = B v w)
    (x y : V) (hx : x ∈ isotypic δ ρ) (hy : y ∈ isotypic τ ρ) : B x y = 0 := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨s, rfl⟩ := hy
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul g v =>
      let C : U →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ := (B.compl₂ g.toLinearMap).comp f.toLinearMap
      have hC : ∀ k u v, C (δ k u) (τ k v) = C u v := by
        intro k u v
        change B (f (δ k u)) (g (τ k v)) = B (f u) (g v)
        rw [f.isIntertwining, g.isIntertwining, hinv]
      exact invariant_pairing_zero_of_positive_reference δ τ p hs hp hpinv C hC u v
    | add s t hs ht => simp only [map_add, hs, ht, add_zero]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, add_zero]

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

include hb in
/-- Schur orthogonality for an invariant sesquilinear pairing of inequivalent compact types. -/
theorem compact_invariant_pairing_zero
    [IsIrreducible δ] [IsIrreducible σ] [IsEmpty (Representation.Equiv δ σ)]
    (hcont : ∀ v, Continuous fun k ↦ σ k v) (u : U) (v : E) : b u v = 0 :=
  invariant_pairing_zero_of_positive_reference δ σ (averagedHermitianForm σ hcont)
    (averagedHermitianForm_symm σ hcont) (averagedHermitianForm_positive σ hcont)
    (averagedHermitianForm_invariant σ hcont) b hb u v

/-- Inequivalent compact types are orthogonal on their full isotypic spaces. -/
theorem compact_isotypic_orthogonal
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    [IsIrreducible δ] [IsIrreducible σ] [IsEmpty (Representation.Equiv δ σ)]
    (hcont : ∀ v, Continuous fun k ↦ σ k v) (ρ : Representation ℂ K V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hinv : ∀ k v w, B (ρ k v) (ρ k w) = B v w)
    (x y : V) (hx : x ∈ isotypic δ ρ) (hy : y ∈ isotypic σ ρ) : B x y = 0 :=
  isotypic_orthogonal_of_positive_reference δ σ (averagedHermitianForm σ hcont)
    (averagedHermitianForm_symm σ hcont) (averagedHermitianForm_positive σ hcont)
    (averagedHermitianForm_invariant σ hcont) ρ B hinv x y hx hy

end ClassicalFPP
