import ClassicalFPP.SimpleTensorEvaluation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {A B V X : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup X] [Module ℂ X] [Module A X] [Module B X]
  [IsScalarTower ℂ A X] [IsScalarTower ℂ B X] [SMulCommClass A B X]

def moduleTensorEvaluationSubmodule (N : Submodule B (V →ₗ[A] X)) :
    V ⊗[ℂ] N →ₗ[ℂ] X :=
  moduleTensorEvaluation.comp (TensorProduct.map LinearMap.id (N.subtype.restrictScalars ℂ))

theorem moduleTensorEvaluationSubmodule_tmul (N : Submodule B (V →ₗ[A] X)) (v : V) (f : N) :
    moduleTensorEvaluationSubmodule N (v ⊗ₜ[ℂ] f) = f.val v := rfl

/-- Every nonzero submodule of the multiplicity space evaluates onto a jointly
irreducible ambient module. -/
theorem moduleTensorEvaluationSubmodule_surjective
    (hX : ∀ S : Submodule ℂ X,
      (∀ a : A, ∀ x ∈ S, a • x ∈ S) →
      (∀ b : B, ∀ x ∈ S, b • x ∈ S) → S = ⊥ ∨ S = ⊤)
    (N : Submodule B (V →ₗ[A] X)) (hN : N ≠ ⊥) :
    Function.Surjective (moduleTensorEvaluationSubmodule N) := by
  let E := moduleTensorEvaluationSubmodule N
  let S := E.range
  have hA (a : A) (x : X) (hx : x ∈ S) : a • x ∈ S := by
    obtain ⟨t, rfl⟩ := hx
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero, smul_zero] using S.zero_mem
    | tmul v f => exact ⟨(a • v) ⊗ₜ[ℂ] f, f.val.map_smul a v⟩
    | add t u ht hu => simpa only [map_add, smul_add] using S.add_mem ht hu
  have hB (b : B) (x : X) (hx : x ∈ S) : b • x ∈ S := by
    obtain ⟨t, rfl⟩ := hx
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero, smul_zero] using S.zero_mem
    | tmul v f => exact ⟨v ⊗ₜ[ℂ] (b • f), rfl⟩
    | add t u ht hu => simpa only [map_add, smul_add] using S.add_mem ht hu
  have hS : S ≠ ⊥ := by
    obtain ⟨f, hf, hf₀⟩ := N.ne_bot_iff.mp hN
    intro hz
    apply hf₀
    apply LinearMap.ext
    intro v
    change f v = 0
    have hm : f v ∈ S := ⟨v ⊗ₜ[ℂ] (⟨f, hf⟩ : N), rfl⟩
    simpa only [hz, Submodule.mem_bot] using hm
  exact LinearMap.range_eq_top.mp ((hX S hA hB).resolve_left hS)

/-- The multiplicity space is a simple module for the commuting factor. -/
theorem isSimpleModule_multiplicity_of_joint_irreducible [IsSimpleModule A V]
    (hEnd : ∀ f : Module.End A V, ∃ c : ℂ, ∀ v, f v = c • v)
    (hX : ∀ S : Submodule ℂ X,
      (∀ a : A, ∀ x ∈ S, a • x ∈ S) →
      (∀ b : B, ∀ x ∈ S, b • x ∈ S) → S = ⊥ ∨ S = ⊤)
    (i : V →ₗ[A] X) (hi : i ≠ 0) : IsSimpleModule B (V →ₗ[A] X) := by
  let : Nontrivial (V →ₗ[A] X) := ⟨⟨i, 0, hi⟩⟩
  let : Nontrivial V := IsSimpleModule.nontrivial A V
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro N hN
  apply top_unique
  intro f _
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv₀
  let J := TensorProduct.map (LinearMap.id : Module.End ℂ V) (N.subtype.restrictScalars ℂ)
  let L : V ⊗[ℂ] (V →ₗ[A] X) →ₗ[ℂ] (V →ₗ[A] X) :=
    (TensorProduct.lid ℂ (V →ₗ[A] X)).toLinearMap.comp (TensorProduct.map φ LinearMap.id)
  obtain ⟨t, ht⟩ := moduleTensorEvaluationSubmodule_surjective hX N hN
    (moduleTensorEvaluation (v₀ ⊗ₜ[ℂ] f))
  have he : J t = v₀ ⊗ₜ[ℂ] f := moduleTensorEvaluation_injective hEnd ht
  have hL (z : V ⊗[ℂ] N) : L (J z) ∈ N := by
    induction z using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using N.zero_mem
    | tmul v g =>
      change φ v • g.val ∈ N
      exact (N.restrictScalars ℂ).smul_mem _ g.property
    | add z w hz hw => simpa only [map_add] using N.add_mem hz hw
  have hm := hL t
  rw [he] at hm
  simpa [L, hφ] using hm

/-- The external tensor decomposition once a simple first factor has been selected.
Evaluation intertwines both factor actions by its defining formula on pure tensors. -/
theorem commuting_tensor_decomposition [IsSimpleModule A V]
    (hEnd : ∀ f : Module.End A V, ∃ c : ℂ, ∀ v, f v = c • v)
    (hX : ∀ S : Submodule ℂ X,
      (∀ a : A, ∀ x ∈ S, a • x ∈ S) →
      (∀ b : B, ∀ x ∈ S, b • x ∈ S) → S = ⊥ ∨ S = ⊤)
    (i : V →ₗ[A] X) (hi : i ≠ 0) :
    IsSimpleModule B (V →ₗ[A] X) ∧
      ∃ E : V ⊗[ℂ] (V →ₗ[A] X) ≃ₗ[ℂ] X, ∀ v f, E (v ⊗ₜ[ℂ] f) = f v := by
  let : Nontrivial (V →ₗ[A] X) := ⟨⟨i, 0, hi⟩⟩
  have hs : Function.Surjective (moduleTensorEvaluation (A := A) (V := V) (X := X)) := by
    intro x
    obtain ⟨t, ht⟩ := moduleTensorEvaluationSubmodule_surjective (V := V) hX
      (⊤ : Submodule B (V →ₗ[A] X)) top_ne_bot x
    exact ⟨TensorProduct.map LinearMap.id
      ((⊤ : Submodule B (V →ₗ[A] X)).subtype.restrictScalars ℂ) t, ht⟩
  refine ⟨isSimpleModule_multiplicity_of_joint_irreducible hEnd hX i hi,
    LinearEquiv.ofBijective _ ⟨moduleTensorEvaluation_injective hEnd, hs⟩, ?_⟩
  exact moduleTensorEvaluation_tmul

end ClassicalFPP
