import ClassicalFPP.AlgebraicCohomology

/-! Exactness and composition of maps under conjugate-linear equivalences. -/

noncomputable section
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

universe u

namespace Antilinear

variable {U V W U' V' W' : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℂ U] [Module ℂ V] [Module ℂ W]
  [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
  [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
  (a : U ≃ₛₗ[starRingEnd ℂ] U') (b : V ≃ₛₗ[starRingEnd ℂ] V')
  (c : W ≃ₛₗ[starRingEnd ℂ] W')

/-- Conjugation of a linear map in the two vector spaces. -/
def hom : (U →ₗ[ℂ] V) ≃ₛₗ[starRingEnd ℂ] (U' →ₗ[ℂ] V') :=
  a.arrowCongr b

theorem eval (f : U →ₗ[ℂ] V) (u : U) : hom a b f (a u) = b (f u) := by
  change b (f (a.symm (a u))) = _
  rw [a.symm_apply_apply]

theorem comp (g : V →ₗ[ℂ] W) (f : U →ₗ[ℂ] V) :
    (hom b c g).comp (hom a b f) = hom a c (g.comp f) := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := a.surjective x
  rw [LinearMap.comp_apply,eval,eval,eval,LinearMap.comp_apply]

theorem injective_iff (f : U →ₗ[ℂ] V) :
    Function.Injective (hom a b f) ↔ Function.Injective f := by
  constructor
  · intro h x y e
    apply a.injective
    apply h
    rw [eval,eval,e]
  intro h x y e
  obtain ⟨x,rfl⟩ := a.surjective x
  obtain ⟨y,rfl⟩ := a.surjective y
  rw [eval,eval] at e
  exact congrArg a (h (b.injective e))

theorem mem_range (f : U →ₗ[ℂ] V) (v : V) :
    b v ∈ LinearMap.range (hom a b f) ↔ v ∈ LinearMap.range f := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := a.surjective x
    rw [eval] at hx
    exact ⟨x,b.injective hx⟩
  rintro ⟨x,rfl⟩
  exact ⟨a x,eval a b f x⟩

theorem surjective {f : U →ₗ[ℂ] V} (hf : Function.Surjective f) :
    Function.Surjective (hom a b f) := by
  intro z
  obtain ⟨v,rfl⟩ := b.surjective z
  exact (mem_range a b f v).mpr (hf v)

theorem mem_ker (f : U →ₗ[ℂ] V) (u : U) :
    a u ∈ LinearMap.ker (hom a b f) ↔ u ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker,eval,LinearMap.mem_ker,map_eq_zero_iff _ b.injective]

theorem exact_at {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (hom a b f) = LinearMap.ker (hom b c g) := by
  ext v
  obtain ⟨v,rfl⟩ := b.surjective v
  rw [mem_range,mem_ker,h]

end Antilinear
end ClassicalFPP.Representations
