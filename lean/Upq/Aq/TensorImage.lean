import Upq.Aq.TensorInduction
import Upq.Aq.TensorSeries
import ClassicalFPP.PairTensorCoherence

/-! # The Harish–Chandra property for quotients of tensor products -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

open Representations Langlands.HarishChandra
variable {M N : Representations.{0} G.pair}

theorem hc_image (hc : M.IsHarishChandra) {φ : M ⟶ N}
    (ho : Function.Surjective (linearMap φ)) : N.IsHarishChandra := by
  refine N.isHarishChandra_iff.mpr ⟨?_,admissible_of_subquotient G.algebraic.linearReductivity
    ⟨M,𝟙 M,φ,Function.injective_id,ho⟩ (M.admissible hc)⟩
  obtain ⟨S,hS,h⟩ := (lie_generation_iff M.action).mp (M.isHarishChandra_iff.mp hc).1
  apply (lie_generation_iff N.action).mpr
  refine ⟨linearMap φ '' S,hS.image _,fun U hu hs ↦ ?_⟩
  have hk := h (U.comap (linearMap φ)) (fun v hv ↦ hu ⟨v,hv,rfl⟩) (by
    intro x v hv
    change linearMap φ (M.action x v) ∈ U
    rw [show linearMap φ (M.action x v) = N.action x (linearMap φ v) from
      (morphism_intertwines φ).1 x v]
    exact hs x hv)
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := ho v
  exact (show x ∈ U.comap (linearMap φ) by rw [hk]; trivial)

theorem hc_tensor (T : Representations.{0} G.pair) [FiniteDimensional ℂ T.V]
    (hc : M.IsHarishChandra) : ((ambientTensor T).obj M).IsHarishChandra := by
  let D := finiteDualModule G.algebraic.separates T
  exact hc_image (finite_tensor D hc)
    (surjective_of_epi (tensorCommIso G.algebraic.separates D M).hom)

end Upq.Aq.Pf.Isotropic
end
