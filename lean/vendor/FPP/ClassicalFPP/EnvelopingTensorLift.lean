import SharedGK.Modules.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {R U W X Y : Type*} [Ring R] [Algebra ℂ R]
  [AddCommGroup U] [Module ℂ U] [Module R U] [IsScalarTower ℂ R U] [Module.Projective R U]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Module R X] [IsScalarTower ℂ R X]
  [SMulCommClass ℂ R X]
  [AddCommGroup Y] [Module ℂ Y] [Module R Y] [IsScalarTower ℂ R Y]
  [SMulCommClass ℂ R Y]

/-- A tensor evaluation linear over the first factor lifts through a surjection when
the first factor is projective over that algebra. -/
theorem exists_tensorLift (p : X →ₗ[R] Y) (hp : Function.Surjective p)
    (f : U ⊗[ℂ] W →ₗ[ℂ] Y)
    (hf : ∀ (r : R) (u : U) (w : W), f ((r • u) ⊗ₜ[ℂ] w) = r • f (u ⊗ₜ[ℂ] w)) :
    ∃ g : U ⊗[ℂ] W →ₗ[ℂ] X, (p.restrictScalars ℂ).comp g = f ∧
      ∀ (r : R) (u : U) (w : W), g ((r • u) ⊗ₜ[ℂ] w) = r • g (u ⊗ₜ[ℂ] w) := by
  let pC := p.restrictScalars ℂ
  let P : (W →ₗ[ℂ] X) →ₗ[R] (W →ₗ[ℂ] Y) :=
    { toFun := fun v ↦ pC.comp v
      map_add' := fun v w ↦ LinearMap.ext fun z ↦ pC.map_add (v z) (w z)
      map_smul' := fun r v ↦ LinearMap.ext fun w ↦ p.map_smul r (v w) }
  have hP : Function.Surjective P := by
    obtain ⟨s, hs⟩ := pC.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
    intro v
    exact ⟨s.comp v, LinearMap.ext fun w ↦ LinearMap.congr_fun hs (v w)⟩
  let F : U →ₗ[R] (W →ₗ[ℂ] Y) :=
    { toFun := TensorProduct.curry f
      map_add' := (TensorProduct.curry f).map_add
      map_smul' := fun r u ↦ LinearMap.ext (hf r u) }
  obtain ⟨G, hG⟩ := Module.projective_lifting_property P F hP
  refine ⟨TensorProduct.lift (G.restrictScalars ℂ), ?_, ?_⟩
  · apply TensorProduct.ext'
    intro u w
    exact LinearMap.congr_fun (LinearMap.congr_fun hG u) w
  · intro r u w
    exact LinearMap.congr_fun (G.map_smul r u) w

end ClassicalFPP
