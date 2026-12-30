import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Data.Complex.Basic

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {A V X : Type*} [Ring A] [Algebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup X] [Module ℂ X] [Module A X] [IsScalarTower ℂ A X]

def moduleTensorEvaluation : V ⊗[ℂ] (V →ₗ[A] X) →ₗ[ℂ] X :=
  TensorProduct.lift (LinearMap.restrictScalarsₗ (S := A) (M := V) (N := X) (R := ℂ) (R₁ := ℂ)).flip

theorem moduleTensorEvaluation_tmul (v : V) (f : V →ₗ[A] X) :
    moduleTensorEvaluation (v ⊗ₜ[ℂ] f) = f v := rfl

/-- Evaluation on a simple factor with scalar endomorphisms is injective,
including when the factor and the multiplicity space are infinite-dimensional. -/
theorem moduleTensorEvaluation_injective [IsSimpleModule A V]
    (hEnd : ∀ f : Module.End A V, ∃ c : ℂ, ∀ v, f v = c • v) :
    Function.Injective (moduleTensorEvaluation (A := A) (V := V) (X := X)) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  let e := Module.Free.chooseBasis ℂ V
  obtain ⟨q, hq⟩ := TensorProduct.eq_repr_basis_left e t
  have hqzero (i) : q i = 0 := by
    by_cases hi : i ∈ q.support
    · apply LinearMap.ext
      intro v
      change q i v = 0
      let F : Module.End ℂ V := (e.coord i).smulRight v
      let G : Module.End (Module.End A V) V :=
        { toFun := F
          map_add' := F.map_add
          map_smul' := by
            intro f x
            obtain ⟨c, hc⟩ := hEnd f
            change F (f x) = f (F x)
            simp only [hc, map_smul] }
      obtain ⟨a, ha⟩ := jacobson_density G (q.support.image e)
      have hacts (j) (hj : j ∈ q.support) : a • e j = if j = i then v else 0 := by
        have h := ha (e j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        change F (e j) = a • e j at h
        rw [← h]
        by_cases hji : j = i
        · subst j
          simp [F]
        · simp [F, hji]
      have hs : (∑ j ∈ q.support, q j (a • e j)) = 0 := by
        have h := congrArg (fun x : X => a • x) ht
        rw [← hq] at h
        change a • moduleTensorEvaluation (∑ j ∈ q.support, e j ⊗ₜ[ℂ] q j) = a • 0 at h
        rw [map_sum, Finset.smul_sum, smul_zero] at h
        simpa only [moduleTensorEvaluation_tmul, ← LinearMap.map_smul] using h
      rw [Finset.sum_eq_single_of_mem i hi] at hs
      · simpa [hacts i hi] using hs
      · intro j hj hji
        rw [hacts j hj, if_neg hji, map_zero]
    · exact not_ne_iff.mp (fun h => hi (Finsupp.mem_support_iff.mpr h))
  have hz : q = 0 := Finsupp.ext hqzero
  rw [← hq, hz]
  simp

end ClassicalFPP
