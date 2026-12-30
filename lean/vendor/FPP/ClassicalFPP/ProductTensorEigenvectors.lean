import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorCommonEigenvector
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.TensorProduct.Basic

noncomputable section

open scoped TensorProduct
open Langlands.RealCoveringGroups

namespace ClassicalFPP

/-- Prescribed common eigenvectors for the two tensor factors exist
simultaneously exactly when they exist in both factors. Zero eigenvalues
include the annihilation equations for highest-weight vectors. -/
theorem exists_externalTensor_commonEigenvector_iff {k U V ι κ : Type*} [Field k]
    [AddCommGroup U] [Module k U] [Nontrivial U]
    [AddCommGroup V] [Module k V] [Nontrivial V]
    (f : ι → Module.End k U) (g : κ → Module.End k V)
    (a : ι → k) (b : κ → k) :
    (∃ z : U ⊗[k] V, z ≠ 0 ∧
      (∀ i, TensorProduct.map (f i) (LinearMap.id : V →ₗ[k] V) z = a i • z) ∧
      ∀ j, TensorProduct.map (LinearMap.id : U →ₗ[k] U) (g j) z = b j • z) ↔
      (∃ u : U, u ≠ 0 ∧ ∀ i, f i u = a i • u) ∧
      (∃ v : V, v ≠ 0 ∧ ∀ j, g j v = b j • v) := by
  constructor
  · rintro ⟨z, hz, hf, hg⟩
    refine ⟨(exists_commonEigenvector_tensor_id_iff (U := U) (V := V) f a).mp
      ⟨z, hz, hf⟩, ?_⟩
    apply (exists_commonEigenvector_tensor_id_iff (U := V) (V := U) g b).mp
    refine ⟨TensorProduct.comm k U V z, ?_, fun j => ?_⟩
    · intro he
      exact hz ((TensorProduct.comm k U V).injective
        (he.trans (TensorProduct.comm k U V).map_zero.symm))
    · rw [TensorProduct.map_comm, hg j, map_smul]
  · rintro ⟨⟨u, hu, hf⟩, ⟨v, hv, hg⟩⟩
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv
    refine ⟨u ⊗ₜ[k] v, ?_, fun i => ?_, fun j => ?_⟩
    · intro he
      have he := congrArg (LinearMap.tensorComponent φ) he
      exact hu (by simpa only [LinearMap.tensorComponent_tmul, hφ, one_smul, map_zero] using he)
    · rw [TensorProduct.map_tmul, LinearMap.id_apply, hf i, ← TensorProduct.smul_tmul']
    · rw [TensorProduct.map_tmul, LinearMap.id_apply, hg j, TensorProduct.tmul_smul]

end ClassicalFPP
