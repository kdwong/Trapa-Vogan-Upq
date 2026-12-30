import ClassicalFPP.IsotypicProjection
import ClassicalFPP.RationalCompactForms
import SharedGK.Modules.Basic

/-! Definite sign on a compact type of multiplicity one. -/
noncomputable section
open Representation
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP

variable {K U V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Schur's lemma determines the sign of a compact invariant pairing
on a simple summand from the value at a single vector. -/
theorem simple_compact_positive (δ : Representation ℂ K U) [IsIrreducible δ]
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hinv : ∀ k u v, p (δ k u) (δ k v) = p u v)
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (hb : ∀ k u v, b (δ k u) (δ k v) = b u v)
    (u : U) (hu : 0 < (b u u).re) :
    ∀ v : U, v ≠ 0 → 0 < (b v v).re := by
  let : InnerProductSpace.Core ℂ U := positiveHermitianCore p hs hp
  let : NormedAddCommGroup U := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ U := InnerProductSpace.ofCore inferInstance
  let T := pairingIntertwiner δ δ hinv b hb
  have hne : (1 : δ.IntertwiningMap δ) ≠ 0 := by
    intro h
    have he : u = 0 := congrArg (fun f : δ.IntertwiningMap δ ↦ f u) h
    simp [he] at hu
  have hm : Module.finrank ℂ (δ.IntertwiningMap δ) = 1 := by simp
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hm T
  have he (v : U) : (b v v).re = (conj z).re * (p v v).re := by
    have hv : p (T v) v = b v v := pairingIntertwiner_eval δ δ hinv b hb v v
    have ht : T v = z • v := congrArg (fun f : δ.IntertwiningMap δ ↦ f v) hz.symm
    have hr : (p v v).im = 0 := Complex.conj_eq_iff_im.mp (hs.eq v v)
    rw [← hv,ht,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,Complex.mul_re,hr,mul_zero,sub_zero]
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  rw [he] at hu
  intro v hv
  rw [he]
  exact mul_pos (pos_of_mul_pos_left hu (hp u hu').le) (hp v hv)

theorem isotypic_positive_of_multiplicity_one
    (δ : Representation ℂ K U) [IsIrreducible δ] (ρ : Representation ℂ K V)
    (hm : Module.finrank ℂ (δ.IntertwiningMap ρ) = 1)
    (p : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hinv : ∀ k u v, p (δ k u) (δ k v) = p u v)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ k u v, b (ρ k u) (ρ k v) = b u v)
    (u : V) (hu : u ∈ isotypic δ ρ) (hpos : 0 < (b u u).re) :
    ∀ v ∈ isotypic δ ρ, v ≠ 0 → 0 < (b v v).re := by
  letI : Module.Finite ℂ (δ.IntertwiningMap ρ) := Module.finite_of_finrank_eq_succ hm
  obtain ⟨j,hj⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (δ.IntertwiningMap ρ) by rw [hm]; decide)
  rw [isotypic_eq_range_of_multiplicity_one δ ρ j hj hm] at hu ⊢
  obtain ⟨x,rfl⟩ := hu
  rintro _ ⟨y,rfl⟩ hy
  let f : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ := (b.compl₂ j.toLinearMap).comp j.toLinearMap
  have hf : ∀ k u v, f (δ k u) (δ k v) = f u v := by
    intro k u v
    change b (j (δ k u)) (j (δ k v)) = b (j u) (j v)
    rw [j.isIntertwining,j.isIntertwining,hb]
  exact simple_compact_positive δ p hs hp hinv f hf x hpos y
    (fun h ↦ hy (by rw [h,map_zero]))

end ClassicalFPP
