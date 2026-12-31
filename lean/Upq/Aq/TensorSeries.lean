import Upq.Aq.TensorContragredient
import Upq.Aq.FiniteSeries
import ClassicalFPP.CompactFiniteMultiplicityCuts

/-! # Finite length of tensor products with simple Harish–Chandra modules -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule Langlands.HarishChandra
open scoped TensorProduct
namespace Upq.Aq.Pf
open Representations TensorLength
variable {p q : ℕ} {G : UnitaryPair p q}
  (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] {X : Representations.{0} G.pair}

local notation "B" => tensorProduct W X G.algebraic.separates

theorem finite_tensor (hc : X.IsHarishChandra) : (B).IsHarishChandra := by
  refine ((B).isHarishChandra_iff).mpr ⟨generated W.action hc.2.2,?_⟩
  let _ := W.coaction
  let _ := X.coaction
  rw [tensorProduct_coaction]
  intro n d _
  exact finite_hom_tensor_of_finiteMultiplicity X.coaction W.coaction d
    G.algebraic.separates (X.finite_compactHom hc)

omit [FiniteDimensional ℂ W.V] in
theorem compact_tensor :
    (B).compactAction = W.compactAction.tprod X.compactAction := by
  let _ := W.coaction
  let _ := X.coaction
  rw [← (B).action_coaction,← W.action_coaction,← X.action_coaction,tensorProduct_coaction]
  apply MonoidHom.ext
  intro k
  apply TensorProduct.ext'
  intro w v
  refine (G.algebraic.action_apply (TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] G.A₀) W.V X.V)
    k (w ⊗ₜ[ℂ] v)).trans ?_
  refine (atPoint_tensor (G.algebraic.point k) W.coaction X.coaction w v).trans ?_
  rw [← G.algebraic.action_apply,← G.algebraic.action_apply]
  rfl

/-- The finite contragredient is a submodule of the tensor product of
the contragredients. The two chain conditions therefore hold. -/
theorem tensor_series (hc : X.IsHarishChandra) (hs : X.IsIrreducible) :
    ∃ A, Series G (B) A := by
  have := G.algebraic.pair.finite
  have : (joint X.compactAction X.lieAction).IsIrreducible := X.joint_eq.symm ▸ hs.joint
  apply series_of_artinian (finite_tensor W hc)
  have h := joint_artinian (Langlands.HarishChandra.tensor W.isGK X.isGK)
    (dual_tensor X.isGK W.isGK (dual_generated X.isGK hc.2.1))
  have he : joint (W.compactAction.tprod X.compactAction) (diagonal W.lieAction X.lieAction)
      = (B).obj.ρ := by
    rw [← compact_tensor,← (B).joint_eq]
    rfl
  rwa [he] at h

end Upq.Aq.Pf
end
